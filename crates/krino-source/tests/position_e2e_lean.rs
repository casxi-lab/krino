//! Pinned-toolchain end-to-end multi-byte position conversion test.
//!
//! Runs the pinned Lean toolchain (`lean --server` LSP and `lean --json`) on a
//! multi-unit virtual module containing 4-byte astral scalars (`𝔽`), 3-byte
//! scalars (`ℕ`), and combining sequences (`a\u{0301}`), and verifies that
//! diagnostics converted through `krino-source` land on the exact expected
//! UTF-8 byte slices inside each unit.

#![forbid(unsafe_code)]

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn e2e_multibyte_diagnostics_map_to_exact_unit_identifiers() {
    #[cfg(not(target_os = "linux"))]
    {
        panic!("linux only");
    }
    #[cfg(target_os = "linux")]
    {
        linux_e2e::run();
    }
}

#[cfg(target_os = "linux")]
mod linux_e2e {
    use std::fmt::Write as _;
    use std::fs;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::process::{Child, Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::mpsc;
    use std::thread;
    use std::time::{Duration, Instant};

    use krino_source::{
        ByteRange, LeanJsonPosition, LeanJsonRange, LspPosition, LspRange, ModuleSegment,
        NormalizedSource, SegmentTable, SourceIndex, UnitId, VirtualModuleIndex,
        VirtualRangeMapping,
    };

    const STEP_TIMEOUT: Duration = Duration::from_secs(30);
    static SEQ: AtomicU64 = AtomicU64::new(1);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let n = SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir()
                .join(format!("krino-source-pos-e2e-{}-{n}", std::process::id()));
            let mut b = fs::DirBuilder::new();
            b.mode(0o700);
            b.create(&p).expect("create temp dir");
            Self(p)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// Ensures the spawned `lean --server` or `lean --json` child is always
    /// terminated and reaped even if an assertion panics mid-test or the server
    /// ignores `exit`.
    struct ChildGuard(Option<Child>);

    impl ChildGuard {
        fn wait_exit_bounded(&mut self, timeout: Duration) {
            let Some(child) = self.0.as_mut() else {
                return;
            };
            let dl = Instant::now() + timeout;
            while Instant::now() < dl {
                match child.try_wait() {
                    Ok(Some(_)) => {
                        self.0 = None;
                        return;
                    }
                    Ok(None) => thread::sleep(Duration::from_millis(10)),
                    Err(_) => break,
                }
            }
            self.kill_and_reap();
        }

        fn kill_and_reap(&mut self) {
            let Some(mut child) = self.0.take() else {
                return;
            };
            let _ = child.kill();
            let dl = Instant::now() + Duration::from_secs(3);
            while Instant::now() < dl {
                match child.try_wait() {
                    Ok(Some(_)) | Err(_) => return,
                    Ok(None) => thread::sleep(Duration::from_millis(10)),
                }
            }
        }
    }

    impl Drop for ChildGuard {
        fn drop(&mut self) {
            self.kill_and_reap();
        }
    }

    fn file_uri(path: &Path) -> String {
        let mut out = String::from("file://");
        for b in path.as_os_str().as_encoded_bytes() {
            if b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~') {
                out.push(*b as char);
            } else {
                let _ = write!(out, "%{b:02X}");
            }
        }
        out
    }

    fn read_lsp_frame<R: BufRead>(reader: &mut R) -> Option<String> {
        let mut content_len: Option<usize> = None;
        let mut line = String::new();
        loop {
            line.clear();
            if reader.read_line(&mut line).ok()? == 0 {
                return None;
            }
            let t = line.trim_end_matches(['\r', '\n']);
            if t.is_empty() {
                if content_len.is_some() {
                    break;
                }
                continue;
            }
            if let Some((k, v)) = t.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                content_len = v.trim().parse().ok();
            }
        }
        let len = content_len?;
        let mut buf = vec![0u8; len];
        reader.read_exact(&mut buf).ok()?;
        String::from_utf8(buf).ok()
    }

    fn write_lsp_frame<W: Write>(writer: &mut W, json_body: &str) {
        let header = format!("Content-Length: {}\r\n\r\n", json_body.len());
        writer.write_all(header.as_bytes()).expect("write header");
        writer.write_all(json_body.as_bytes()).expect("write body");
        writer.flush().expect("flush");
    }

    /// Extracts the `{...}` object immediately following `"key":` regardless of
    /// sibling key order.
    fn extract_braced_object<'a>(slice: &'a str, key: &str) -> Option<&'a str> {
        let pat = format!("\"{key}\":");
        let after_key = &slice[slice.find(&pat)? + pat.len()..];
        let trimmed = after_key.trim_start();
        if !trimmed.starts_with('{') {
            return None;
        }
        let mut depth = 0usize;
        for (idx, ch) in trimmed.char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(&trimmed[..=idx]);
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Extracts an integer value for `"key":<num>` from a JSON object slice.
    fn extract_u32_field(slice: &str, key: &str) -> Option<u32> {
        let pat = format!("\"{key}\":");
        let idx = slice.find(&pat)? + pat.len();
        let rest = slice[idx..].trim_start();
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        digits.parse().ok()
    }

    /// Extracts the LSP diagnostic `range` from a `publishDiagnostics`
    /// notification containing `needle`, independent of JSON object key order.
    fn find_lsp_diag_range(msg: &str, needle: &str) -> Option<LspRange> {
        if !msg.contains("\"textDocument/publishDiagnostics\"") || !msg.contains(needle) {
            return None;
        }
        let diags_start = msg.find("\"diagnostics\":[")?;
        let mut rest = &msg[diags_start..];
        while let Some(obj_start) = rest.find('{') {
            let mut depth = 0usize;
            let mut in_str = false;
            let mut esc = false;
            let mut obj_end = None;
            for (i, ch) in rest[obj_start..].char_indices() {
                if in_str {
                    if esc {
                        esc = false;
                    } else if ch == '\\' {
                        esc = true;
                    } else if ch == '"' {
                        in_str = false;
                    }
                } else {
                    match ch {
                        '"' => in_str = true,
                        '{' => depth += 1,
                        '}' => {
                            depth -= 1;
                            if depth == 0 {
                                obj_end = Some(obj_start + i);
                                break;
                            }
                        }
                        _ => {}
                    }
                }
            }
            let end = obj_end?;
            let obj = &rest[obj_start..=end];
            if obj.contains(needle)
                && let Some(range_obj) = extract_braced_object(obj, "range")
                && let Some(start_obj) = extract_braced_object(range_obj, "start")
                && let Some(end_obj) = extract_braced_object(range_obj, "end")
            {
                let sl = extract_u32_field(start_obj, "line")?;
                let sc = extract_u32_field(start_obj, "character")?;
                let el = extract_u32_field(end_obj, "line")?;
                let ec = extract_u32_field(end_obj, "character")?;
                return Some(LspRange::new(
                    LspPosition::new(sl, sc),
                    LspPosition::new(el, ec),
                ));
            }
            rest = &rest[end + 1..];
        }
        None
    }

    /// Extracts Lean `--json` diagnostic range from a JSONL line containing
    /// `needle`, independent of JSON object key order.
    fn find_lean_json_range(stdout: &str, needle: &str) -> Option<LeanJsonRange> {
        for line in stdout.lines() {
            if !line.contains(needle) {
                continue;
            }
            let pos_obj = extract_braced_object(line, "pos")?;
            let end_obj = extract_braced_object(line, "endPos")?;
            let sl = extract_u32_field(pos_obj, "line")?;
            let sc = extract_u32_field(pos_obj, "column")?;
            let el = extract_u32_field(end_obj, "line")?;
            let ec = extract_u32_field(end_obj, "column")?;
            return Some(LeanJsonRange::new(
                LeanJsonPosition::new(sl, sc),
                LeanJsonPosition::new(el, ec),
            ));
        }
        None
    }

    pub fn run() {
        let tc_dir = PathBuf::from(
            std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR")
                .expect("KRINO_LEAN_TOOLCHAIN_DIR must be set"),
        );
        let lean_bin = tc_dir.join("bin").join("lean");
        assert!(lean_bin.is_file(), "missing {}", lean_bin.display());

        let work = TempDir::new();
        let no_lake = work.0.join("no-lake");

        // Build a 2-unit virtual module containing 𝔽 (4B UTF-8 / 2 UTF-16),
        // ℕ (3B UTF-8 / 1 UTF-16), and combining `a\u{0301}` (3B UTF-8 / 2 UTF-16)
        // on the exact same line preceding the failing identifier.
        // Unit 1 uses `abbrev` so `OfNat` resolves cleanly with zero errors.
        let unit1_raw = "abbrev \u{1d53d} := Nat\r\ndef \u{2115}_ok : \u{1d53d} := 1\r\n";
        let unit2_raw = concat!(
            "def check_unicode : \u{1d53d} := let _ := \"\u{1d53d} \u{2115} a\u{0301}\"; ",
            "missing_ident_after_multibyte\n",
        );

        let u1_norm = NormalizedSource::ingest_unit_bytes(unit1_raw.as_bytes()).unwrap();
        let u2_norm = NormalizedSource::ingest_unit_bytes(unit2_raw.as_bytes()).unwrap();
        assert!(u1_norm.crlf_normalized());
        assert!(!u2_norm.crlf_normalized());

        let header = "import Init\n";
        let sentinel = "section _krino_hdr\nend _krino_hdr\n";
        let sep = "section _krino_sep\nend _krino_sep\n";

        let mut vsrc = String::new();
        let mut segs = Vec::new();
        let push_hdr = |vsrc: &mut String, segs: &mut Vec<ModuleSegment>, s: &str| {
            let a = vsrc.len();
            vsrc.push_str(s);
            segs.push(ModuleSegment::header(
                ByteRange::new(a, vsrc.len()).unwrap(),
            ));
        };
        let push_syn = |vsrc: &mut String, segs: &mut Vec<ModuleSegment>, s: &str| {
            let a = vsrc.len();
            vsrc.push_str(s);
            segs.push(ModuleSegment::synthetic(
                ByteRange::new(a, vsrc.len()).unwrap(),
            ));
        };
        let push_unit = |vsrc: &mut String, segs: &mut Vec<ModuleSegment>, id: &str, s: &str| {
            let a = vsrc.len();
            vsrc.push_str(s);
            segs.push(ModuleSegment::unit(
                ByteRange::new(a, vsrc.len()).unwrap(),
                UnitId::new(id).unwrap(),
                0,
            ));
        };

        push_hdr(&mut vsrc, &mut segs, header);
        push_syn(&mut vsrc, &mut segs, sentinel);
        push_unit(&mut vsrc, &mut segs, "unit1", u1_norm.text());
        push_syn(&mut vsrc, &mut segs, sep);
        push_unit(&mut vsrc, &mut segs, "unit2", u2_norm.text());

        let vmod = VirtualModuleIndex::new(
            SourceIndex::new(vsrc.as_str()).unwrap(),
            SegmentTable::new(vsrc.len(), segs).unwrap(),
        )
        .unwrap();

        let file_path = work.0.join("multibyte_e2e.lean");
        fs::write(&file_path, &vsrc).expect("write virtual module");

        // 1. Check via `lean --json` (1-based line, 0-based codepoint column) with bounded timeout.
        let mut json_proc = Command::new(&lean_bin)
            .arg("--json")
            .arg(&file_path)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("TMPDIR", &work.0)
            .env("LEAN_SYSROOT", &tc_dir)
            .env("LEAN_NUM_THREADS", "2")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn lean --json");
        let mut json_stdout_pipe = json_proc.stdout.take().expect("lean --json stdout");
        let mut json_guard = ChildGuard(Some(json_proc));
        let json_reader = thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = json_stdout_pipe.read_to_end(&mut buf);
            String::from_utf8_lossy(&buf).into_owned()
        });
        let json_exited_in_time = {
            let dl = Instant::now() + STEP_TIMEOUT;
            let mut done = false;
            while Instant::now() < dl {
                if let Some(child) = json_guard.0.as_mut() {
                    match child.try_wait() {
                        Ok(Some(_)) => {
                            json_guard.0 = None;
                            done = true;
                            break;
                        }
                        Ok(None) => thread::sleep(Duration::from_millis(10)),
                        Err(_) => break,
                    }
                } else {
                    done = true;
                    break;
                }
            }
            if !done {
                json_guard.kill_and_reap();
            }
            done
        };
        let json_stdout = json_reader.join().expect("join lean --json reader");
        assert!(
            json_exited_in_time,
            "lean --json timed out after {STEP_TIMEOUT:?}"
        );
        let json_error_lines: Vec<&str> = json_stdout
            .lines()
            .filter(|l| l.contains("\"severity\":\"error\""))
            .collect();
        assert_eq!(
            json_error_lines.len(),
            1,
            "expected unit 1 to have zero errors and unit 2 to produce exactly 1 error; got:\n{json_stdout}"
        );
        let j_range = find_lean_json_range(&json_stdout, "missing_ident_after_multibyte")
            .unwrap_or_else(|| panic!("expected lean --json diagnostic, got:\n{json_stdout}"));
        let j_mapped = vmod
            .lean_json_range_to_mapping_strict(j_range)
            .expect("strict lean --json conversion");
        match j_mapped {
            VirtualRangeMapping::SingleUnit(ur) => {
                assert_eq!(ur.unit.as_str(), "unit2");
                assert_eq!(
                    ur.range.slice(u2_norm.text()).unwrap(),
                    "missing_ident_after_multibyte"
                );
            }
            other => panic!("expected SingleUnit(unit2) from lean --json, got {other:?}"),
        }

        // 2. Check via real `lean --server` LSP (0-based line, UTF-16 column).
        let mut child_proc = Command::new(&lean_bin)
            .arg("--server")
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("TMPDIR", &work.0)
            .env("LEAN_SYSROOT", &tc_dir)
            .env("LEAN_NUM_THREADS", "2")
            .env("LAKE", &no_lake)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn lean --server");

        let mut stdin = child_proc.stdin.take().expect("stdin");
        let stdout = child_proc.stdout.take().expect("stdout");
        let mut child = ChildGuard(Some(child_proc));
        let (tx, rx) = mpsc::channel();
        let reader_handle = thread::spawn(move || {
            let mut br = BufReader::new(stdout);
            while let Some(frame) = read_lsp_frame(&mut br) {
                if tx.send(frame).is_err() {
                    break;
                }
            }
        });

        write_lsp_frame(
            &mut stdin,
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}"#,
        );
        let deadline = Instant::now() + STEP_TIMEOUT;
        let mut got_init = false;
        while Instant::now() < deadline {
            match rx.recv_timeout(Duration::from_millis(200)) {
                Ok(msg) => {
                    if msg.contains("\"id\":1") {
                        got_init = true;
                        break;
                    }
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            }
        }
        assert!(got_init, "timed out waiting for initialize response");
        write_lsp_frame(
            &mut stdin,
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        );

        let uri = file_uri(&file_path);
        let escaped_vsrc = vsrc
            .replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n");
        let open_msg = format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"lean4","version":1,"text":"{escaped_vsrc}"}},"dependencyBuildMode":"never"}}}}"#
        );
        write_lsp_frame(&mut stdin, &open_msg);
        let wait_msg = format!(
            r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/waitForDiagnostics","params":{{"uri":"{uri}","version":1}}}}"#
        );
        write_lsp_frame(&mut stdin, &wait_msg);

        let mut lsp_range = None;
        let mut got_wait = false;
        let mut received = Vec::new();
        let diag_deadline = Instant::now() + STEP_TIMEOUT;
        while Instant::now() < diag_deadline && !got_wait {
            match rx.recv_timeout(Duration::from_millis(200)) {
                Ok(msg) => {
                    if let Some(r) = find_lsp_diag_range(&msg, "missing_ident_after_multibyte") {
                        lsp_range = Some(r);
                    }
                    if msg.contains("\"id\":2") {
                        got_wait = true;
                    }
                    received.push(msg);
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            }
        }

        write_lsp_frame(
            &mut stdin,
            r#"{"jsonrpc":"2.0","id":3,"method":"shutdown","params":null}"#,
        );
        write_lsp_frame(
            &mut stdin,
            r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
        );
        drop(stdin);
        child.wait_exit_bounded(Duration::from_secs(5));
        let _ = reader_handle.join();

        assert!(
            got_wait,
            "waitForDiagnostics did not complete; msgs={received:?}"
        );
        let lsp_range = lsp_range.unwrap_or_else(|| {
            panic!("expected LSP diagnostic for missing_ident_after_multibyte; msgs={received:?}")
        });
        // Confirm the LSP UTF-16 column exceeds the Lean --json codepoint column
        // by exactly 2 because two 4-byte astral `𝔽` scalars precede the
        // identifier on that line (`: 𝔽 := let _ := "𝔽 ℕ á"; missing_ident...`).
        assert_eq!(
            lsp_range.start.character,
            j_range.start.column + 2,
            "expected UTF-16 column ({}) == codepoint column ({}) + 2 from two astral 𝔽 scalars",
            lsp_range.start.character,
            j_range.start.column
        );
        let lsp_mapped = vmod
            .lsp_range_to_mapping_strict(lsp_range)
            .expect("strict LSP conversion");
        match lsp_mapped {
            VirtualRangeMapping::SingleUnit(ur) => {
                assert_eq!(ur.unit.as_str(), "unit2");
                assert_eq!(
                    ur.range.slice(u2_norm.text()).unwrap(),
                    "missing_ident_after_multibyte"
                );
            }
            other => panic!("expected SingleUnit(unit2) from LSP, got {other:?}"),
        }
    }
}
