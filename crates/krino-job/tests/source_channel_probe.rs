//! Integration probe for Lean source channels, watchdog teardown, Lake
//! isolation, header/unit boundaries, incremental elaboration lookback, and
//! UTF-16 / CR position edge cases on Linux.

#![forbid(unsafe_code)]

#[test]
#[ignore = "requires pinned Lean toolchain"]
fn probe_source_channels_and_lean_behavior() {
    #[cfg(not(target_os = "linux"))]
    {
        panic!("linux only");
    }
    #[cfg(target_os = "linux")]
    {
        linux_probe::run();
    }
}

#[cfg(target_os = "linux")]
mod linux_probe {
    use std::collections::BTreeMap;
    use std::fmt::{self, Write as _};
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, BufRead, BufReader, Read, Write};
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdin, Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::mpsc::{self, Receiver};
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread::{self, JoinHandle};
    use std::time::{Duration, Instant};

    use krino_job::{
        CancelAck, CancelReason, CgroupPolicy, CompileRoleConfig, HostBackend, HostBackendConfig,
        HostCommandSpec, JobBudget, JobClock, JobLayer, JobPhase, JobSpec, ManualClock,
        OutputLimits, SnapshotDigest, StreamLimit, Versions, WorkerRoleConfig,
    };

    const SUITE_BUDGET: Duration = Duration::from_secs(520);
    const HARD_DEADLINE: Duration = Duration::from_secs(600);
    const STEP_TIMEOUT: Duration = Duration::from_secs(30);
    const GIT_TIMEOUT: Duration = Duration::from_secs(60);
    const REPL_BUILD_TIMEOUT: Duration = Duration::from_secs(180);
    const MAX_JSON_BYTES: usize = 16 * 1024 * 1024;
    const MAX_JSON_DEPTH: usize = 128;
    const MAX_CAPTURE_BYTES: usize = 256 * 1024;
    const REPL_REPO_URL: &str = "https://github.com/leanprover-community/repl.git";
    const REPL_TAG_COMMIT: &str = "a82fa1a9e4bbfb669e9d2c36dab876dd0aa68b68";
    const REPL_MASTER_COMMIT: &str = "2fcea87375902135ed734335dfbe21f2025ce548";

    const COLD_MINIMAL_SRC: &str = "def cold_ok : Nat := 1\n";
    const FAIR_EDIT_BASE_UNIT: &str = "def shared_base : Nat := 42\n";
    const FAIR_EDIT_UNIT2_V1: &str = concat!(
        "theorem add_assoc_ind (a b c : Nat) : (a + b) + c = a + (b + c) := by\n",
        "  induction c with\n",
        "  | zero => rfl\n",
        "  | succ k ih =>\n",
        "    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]\n",
    );
    const FAIR_EDIT_UNIT2_V2: &str = concat!(
        "theorem add_assoc_ind (a b c : Nat) : (a + b) + c = a + (b + c) := by\n",
        "  induction c with\n",
        "  | zero => rfl\n",
        "  | succ k ih =>\n",
        "    have _ := shared_base\n",
        "    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]\n",
    );

    #[derive(Clone)]
    struct Report(Arc<Mutex<String>>);

    impl Report {
        fn new() -> Self {
            Self(Arc::new(Mutex::new(String::new())))
        }

        fn snapshot(&self) -> String {
            self.0.lock().unwrap_or_else(|e| e.into_inner()).clone()
        }
    }

    impl fmt::Write for Report {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.0.lock().unwrap_or_else(|e| e.into_inner()).push_str(s);
            Ok(())
        }
    }

    const SCOPE_MEM_WRAPPER: &str = "\
cg=$(sed -n 's/^0:://p' /proc/self/cgroup)\n\
pf=\"$1\"; shift\n\
printf '%s\\n' \"$cg\" > \"$pf.cg.tmp\" && mv \"$pf.cg.tmp\" \"$pf.cg\"\n\
/usr/bin/env -i \"$@\"\n\
rc=$?\n\
if [ -r \"/sys/fs/cgroup$cg/memory.peak\" ]; then\n\
  cat \"/sys/fs/cgroup$cg/memory.peak\" > \"$pf.peak.tmp\" 2>/dev/null && mv \"$pf.peak.tmp\" \"$pf.peak\" || true\n\
elif [ -r \"/sys/fs/cgroup$cg/memory.current\" ]; then\n\
  cat \"/sys/fs/cgroup$cg/memory.current\" > \"$pf.peak.tmp\" 2>/dev/null && mv \"$pf.peak.tmp\" \"$pf.peak\" || true\n\
fi\n\
exit \"$rc\"\n";

    static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

    // -----------------------------------------------------------------------
    // Private temporary directory (RAII cleanup)
    // -----------------------------------------------------------------------

    struct ProbeDir {
        path: PathBuf,
    }

    impl ProbeDir {
        fn new(label: &str) -> io::Result<Self> {
            let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "krino-channel-probe-{}-{label}-{seq}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            builder.mode(0o700);
            builder.create(&path)?;
            Ok(Self { path })
        }

        fn path(&self) -> &Path {
            &self.path
        }

        fn join(&self, rel: impl AsRef<Path>) -> PathBuf {
            self.path.join(rel.as_ref())
        }
    }

    impl Drop for ProbeDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    // -----------------------------------------------------------------------
    // Bounded JSON parser and encoder (zero external dependencies)
    // -----------------------------------------------------------------------

    #[derive(Clone, Debug, PartialEq)]
    enum Json {
        Null,
        Bool(bool),
        Int(i64),
        Uint(u64),
        Float(f64),
        Str(String),
        Array(Vec<Json>),
        Object(BTreeMap<String, Json>),
    }

    impl Json {
        fn is_null(&self) -> bool {
            matches!(self, Self::Null)
        }

        fn as_str(&self) -> Option<&str> {
            match self {
                Self::Str(s) => Some(s.as_str()),
                _ => None,
            }
        }

        fn as_i64(&self) -> Option<i64> {
            match self {
                Self::Int(n) => Some(*n),
                _ => None,
            }
        }

        fn as_bool(&self) -> Option<bool> {
            match self {
                Self::Bool(b) => Some(*b),
                _ => None,
            }
        }

        fn as_array(&self) -> Option<&[Json]> {
            match self {
                Self::Array(v) => Some(v.as_slice()),
                _ => None,
            }
        }

        fn as_object(&self) -> Option<&BTreeMap<String, Json>> {
            match self {
                Self::Object(m) => Some(m),
                _ => None,
            }
        }

        fn get(&self, key: &str) -> Option<&Json> {
            self.as_object()?.get(key)
        }

        fn encode(&self) -> String {
            let mut out = String::new();
            self.write_encoded(&mut out);
            out
        }

        fn write_encoded(&self, out: &mut String) {
            match self {
                Self::Null => out.push_str("null"),
                Self::Bool(true) => out.push_str("true"),
                Self::Bool(false) => out.push_str("false"),
                Self::Int(n) => {
                    let _ = write!(out, "{n}");
                }
                Self::Uint(n) => {
                    let _ = write!(out, "{n}");
                }
                Self::Float(f) => {
                    if f.is_finite() {
                        let _ = write!(out, "{f}");
                    } else {
                        out.push_str("null");
                    }
                }
                Self::Str(s) => write_json_str(s, out),
                Self::Array(items) => {
                    out.push('[');
                    for (idx, item) in items.iter().enumerate() {
                        if idx > 0 {
                            out.push(',');
                        }
                        item.write_encoded(out);
                    }
                    out.push(']');
                }
                Self::Object(map) => {
                    out.push('{');
                    for (idx, (k, v)) in map.iter().enumerate() {
                        if idx > 0 {
                            out.push(',');
                        }
                        write_json_str(k, out);
                        out.push(':');
                        v.write_encoded(out);
                    }
                    out.push('}');
                }
            }
        }
    }

    fn write_json_str(s: &str, out: &mut String) {
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                '\u{08}' => out.push_str("\\b"),
                '\u{0c}' => out.push_str("\\f"),
                c if (c as u32) < 0x20 => {
                    let _ = write!(out, "\\u{:04x}", c as u32);
                }
                c => out.push(c),
            }
        }
        out.push('"');
    }

    fn j_obj(pairs: Vec<(&str, Json)>) -> Json {
        let mut map = BTreeMap::new();
        for (k, v) in pairs {
            map.insert(k.to_owned(), v);
        }
        Json::Object(map)
    }

    fn j_str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    struct JsonParser<'a> {
        bytes: &'a [u8],
        pos: usize,
        depth: usize,
    }

    impl<'a> JsonParser<'a> {
        fn parse(input: &'a str) -> Result<Json, String> {
            if input.len() > MAX_JSON_BYTES {
                return Err(format!(
                    "json payload {} exceeds limit {MAX_JSON_BYTES}",
                    input.len()
                ));
            }
            let mut parser = Self {
                bytes: input.as_bytes(),
                pos: 0,
                depth: 0,
            };
            parser.skip_ws();
            let val = parser.parse_value()?;
            parser.skip_ws();
            if parser.pos != parser.bytes.len() {
                return Err(format!("trailing bytes at offset {}", parser.pos));
            }
            Ok(val)
        }

        fn skip_ws(&mut self) {
            while self.pos < self.bytes.len()
                && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
            {
                self.pos += 1;
            }
        }

        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }

        fn parse_value(&mut self) -> Result<Json, String> {
            if self.depth >= MAX_JSON_DEPTH {
                return Err("json nesting depth exceeded".to_owned());
            }
            self.skip_ws();
            let b = self
                .peek()
                .ok_or_else(|| "unexpected end of json".to_owned())?;
            match b {
                b'n' => self.parse_literal(b"null", Json::Null),
                b't' => self.parse_literal(b"true", Json::Bool(true)),
                b'f' => self.parse_literal(b"false", Json::Bool(false)),
                b'"' => self.parse_string().map(Json::Str),
                b'[' => self.parse_array(),
                b'{' => self.parse_object(),
                b'-' | b'0'..=b'9' => self.parse_number(),
                other => Err(format!(
                    "unexpected json byte 0x{other:02x} at {}",
                    self.pos
                )),
            }
        }

        fn parse_literal(&mut self, lit: &[u8], val: Json) -> Result<Json, String> {
            if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
                self.pos += lit.len();
                Ok(val)
            } else {
                Err(format!("invalid literal at {}", self.pos))
            }
        }

        fn parse_hex4(&mut self) -> Result<u16, String> {
            if self.pos + 4 > self.bytes.len() {
                return Err("truncated unicode escape".to_owned());
            }
            let slice = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                .map_err(|_| "invalid utf8 in hex escape".to_owned())?;
            let code = u16::from_str_radix(slice, 16)
                .map_err(|_| format!("invalid hex escape '{slice}'"))?;
            self.pos += 4;
            Ok(code)
        }

        fn parse_string(&mut self) -> Result<String, String> {
            if self.peek() != Some(b'"') {
                return Err("expected string quote".to_owned());
            }
            self.pos += 1;
            let mut out = String::new();
            while self.pos < self.bytes.len() {
                let b = self.bytes[self.pos];
                if b == b'"' {
                    self.pos += 1;
                    return Ok(out);
                }
                if b == b'\\' {
                    self.pos += 1;
                    let esc = self
                        .peek()
                        .ok_or_else(|| "truncated escape sequence".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{08}'),
                        b'f' => out.push('\u{0c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let unit = self.parse_hex4()?;
                            if (0xd800..=0xdbff).contains(&unit) {
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err("unpaired high surrogate in json string".to_owned());
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xdc00..=0xdfff).contains(&low) {
                                    return Err("invalid low surrogate in json string".to_owned());
                                }
                                let scalar = 0x1_0000u32
                                    + ((u32::from(unit) - 0xd800) << 10)
                                    + (u32::from(low) - 0xdc00);
                                let ch = char::from_u32(scalar)
                                    .ok_or_else(|| "invalid unicode scalar".to_owned())?;
                                out.push(ch);
                            } else if let Some(ch) = char::from_u32(u32::from(unit)) {
                                out.push(ch);
                            } else {
                                return Err("invalid unicode escape".to_owned());
                            }
                        }
                        other => return Err(format!("unknown escape byte 0x{other:02x}")),
                    }
                } else if b < 0x20 {
                    return Err(format!("unescaped control byte 0x{b:02x} in json string"));
                } else {
                    let start = self.pos;
                    while self.pos < self.bytes.len()
                        && self.bytes[self.pos] != b'"'
                        && self.bytes[self.pos] != b'\\'
                        && self.bytes[self.pos] >= 0x20
                    {
                        self.pos += 1;
                    }
                    let chunk = std::str::from_utf8(&self.bytes[start..self.pos])
                        .map_err(|_| "invalid utf8 in json string".to_owned())?;
                    out.push_str(chunk);
                }
            }
            Err("unterminated json string".to_owned())
        }

        fn parse_number(&mut self) -> Result<Json, String> {
            let start = self.pos;
            let mut is_float = false;
            if self.peek() == Some(b'-') {
                self.pos += 1;
            }
            if self.peek() == Some(b'0') {
                self.pos += 1;
            } else {
                let d_start = self.pos;
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
                if self.pos == d_start {
                    return Err(format!("invalid number at {start}"));
                }
            }
            if self.peek() == Some(b'.') {
                is_float = true;
                self.pos += 1;
                let f_start = self.pos;
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
                if self.pos == f_start {
                    return Err(format!("invalid fractional number at {start}"));
                }
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                is_float = true;
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                let e_start = self.pos;
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
                if self.pos == e_start {
                    return Err(format!("invalid exponent at {start}"));
                }
            }
            let slice = std::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|_| "invalid utf8 in number".to_owned())?;
            if !is_float {
                if let Ok(i) = slice.parse::<i64>() {
                    return Ok(Json::Int(i));
                }
                if let Ok(u) = slice.parse::<u64>() {
                    return Ok(Json::Uint(u));
                }
            }
            let f = slice
                .parse::<f64>()
                .map_err(|_| format!("invalid float '{slice}'"))?;
            Ok(Json::Float(f))
        }

        fn parse_array(&mut self) -> Result<Json, String> {
            self.pos += 1;
            self.depth += 1;
            let mut items = Vec::new();
            self.skip_ws();
            if self.peek() == Some(b']') {
                self.pos += 1;
                self.depth -= 1;
                return Ok(Json::Array(items));
            }
            loop {
                let item = self.parse_value()?;
                items.push(item);
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b']') => {
                        self.pos += 1;
                        self.depth -= 1;
                        return Ok(Json::Array(items));
                    }
                    _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
                }
            }
        }

        fn parse_object(&mut self) -> Result<Json, String> {
            self.pos += 1;
            self.depth += 1;
            let mut map = BTreeMap::new();
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                self.depth -= 1;
                return Ok(Json::Object(map));
            }
            loop {
                self.skip_ws();
                let key = self.parse_string()?;
                self.skip_ws();
                if self.peek() != Some(b':') {
                    return Err(format!("expected ':' at {}", self.pos));
                }
                self.pos += 1;
                let val = self.parse_value()?;
                map.insert(key, val);
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b'}') => {
                        self.pos += 1;
                        self.depth -= 1;
                        return Ok(Json::Object(map));
                    }
                    _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // General utilities: URI encoding, stats, bounded command runner
    // -----------------------------------------------------------------------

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

    fn format_stats_ms(values: &[u128]) -> String {
        if values.is_empty() {
            return "n/a".to_owned();
        }
        let mut sorted = values.to_vec();
        sorted.sort_unstable();
        let med = sorted[sorted.len() / 2];
        let min = sorted[0];
        let max = sorted[sorted.len() - 1];
        format!("median={med}ms range={min}..{max}ms raw={values:?}")
    }

    fn format_stats_bytes(values: &[Option<u64>]) -> String {
        let present: Vec<u64> = values.iter().filter_map(|v| *v).collect();
        if present.is_empty() {
            return "unavailable".to_owned();
        }
        let mut sorted = present.clone();
        sorted.sort_unstable();
        let med = sorted[sorted.len() / 2];
        let min = sorted[0];
        let max = sorted[sorted.len() - 1];
        format!("median={med}B range={min}..{max}B raw={present:?}")
    }

    fn truncate_text(s: &str, max_chars: usize) -> String {
        let mut chars = s.chars();
        let taken: String = chars.by_ref().take(max_chars).collect();
        if chars.next().is_some() {
            format!("{taken}...[truncated]")
        } else {
            taken
        }
    }

    fn spawn_drain_thread<R: Read + Send + 'static>(mut reader: R) -> JoinHandle<Vec<u8>> {
        thread::spawn(move || {
            let mut captured = Vec::new();
            let mut buf = [0u8; 4096];
            loop {
                match reader.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if captured.len() < MAX_CAPTURE_BYTES {
                            let rem = MAX_CAPTURE_BYTES - captured.len();
                            captured.extend_from_slice(&buf[..n.min(rem)]);
                        }
                    }
                }
            }
            captured
        })
    }

    struct CmdOutput {
        exit_code: Option<i32>,
        timed_out: bool,
        elapsed_ms: u128,
        stdout: String,
        stderr: String,
    }

    fn run_command_timeout(mut cmd: Command, timeout: Duration) -> Result<CmdOutput, String> {
        cmd.stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let start = Instant::now();
        let mut child = cmd
            .spawn()
            .map_err(|e| format!("failed spawning command: {e}"))?;
        let out_handle = child.stdout.take().map(spawn_drain_thread);
        let err_handle = child.stderr.take().map(spawn_drain_thread);

        let mut timed_out = false;
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break Some(st),
                Ok(None) => {
                    if start.elapsed() >= timeout {
                        timed_out = true;
                        let _ = child.kill();
                        let _ = child.wait();
                        break None;
                    }
                    thread::sleep(Duration::from_millis(10));
                }
                Err(e) => return Err(format!("try_wait failed: {e}")),
            }
        };
        let elapsed_ms = start.elapsed().as_millis();
        let stdout_bytes = out_handle.and_then(|h| h.join().ok()).unwrap_or_default();
        let stderr_bytes = err_handle.and_then(|h| h.join().ok()).unwrap_or_default();
        Ok(CmdOutput {
            exit_code: status.and_then(|s| s.code()),
            timed_out,
            elapsed_ms,
            stdout: String::from_utf8_lossy(&stdout_bytes).into_owned(),
            stderr: String::from_utf8_lossy(&stderr_bytes).into_owned(),
        })
    }

    // -----------------------------------------------------------------------
    // Scoped process helper (systemd-run --user --scope with memory.peak)
    // -----------------------------------------------------------------------

    struct ScopedLaunch {
        child: Child,
        meta_prefix: Option<PathBuf>,
        cgroup_path: Option<String>,
        live_peak_bytes: Option<u64>,
    }

    impl ScopedLaunch {
        fn spawn_scoped(
            meta_prefix: PathBuf,
            cwd: Option<&Path>,
            env_pairs: &[(&str, String)],
            program: &Path,
            args: &[&str],
        ) -> Result<Self, String> {
            let mut cmd = Command::new("systemd-run");
            cmd.args([
                "--user",
                "--scope",
                "--quiet",
                "-p",
                "Delegate=yes",
                "-p",
                "MemoryAccounting=yes",
                "--",
                "/bin/sh",
                "-c",
                SCOPE_MEM_WRAPPER,
                "krino-probe",
            ]);
            cmd.arg(&meta_prefix);
            for (k, v) in env_pairs {
                cmd.arg(format!("{k}={v}"));
            }
            cmd.arg(program);
            cmd.args(args);
            if let Some(dir) = cwd {
                cmd.current_dir(dir);
            }
            cmd.stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            let child = cmd
                .spawn()
                .map_err(|e| format!("failed spawning scoped {}: {e}", program.display()))?;
            Ok(Self {
                child,
                meta_prefix: Some(meta_prefix),
                cgroup_path: None,
                live_peak_bytes: None,
            })
        }

        fn spawn_direct(
            cwd: Option<&Path>,
            env_pairs: &[(&str, String)],
            program: &Path,
            args: &[&str],
        ) -> Result<Self, String> {
            let mut cmd = Command::new(program);
            cmd.args(args);
            cmd.env_clear();
            for (k, v) in env_pairs {
                cmd.env(k, v);
            }
            if let Some(dir) = cwd {
                cmd.current_dir(dir);
            }
            cmd.stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            let child = cmd
                .spawn()
                .map_err(|e| format!("failed spawning {}: {e}", program.display()))?;
            Ok(Self {
                child,
                meta_prefix: None,
                cgroup_path: None,
                live_peak_bytes: None,
            })
        }

        fn refresh_cgroup_peak(&mut self) {
            let Some(prefix) = &self.meta_prefix else {
                return;
            };
            if self.cgroup_path.is_none() {
                let cg_file = suffix_path(prefix, ".cg");
                if let Ok(raw) = fs::read_to_string(&cg_file) {
                    let trimmed = raw.trim();
                    if !trimmed.is_empty() {
                        self.cgroup_path = Some(trimmed.to_owned());
                    }
                }
            }
            if let Some(cg) = &self.cgroup_path {
                let cg_dir = Path::new("/sys/fs/cgroup").join(cg.trim_start_matches('/'));
                let val = fs::read_to_string(cg_dir.join("memory.peak"))
                    .or_else(|_| fs::read_to_string(cg_dir.join("memory.current")))
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok());
                if let Some(v) = val {
                    self.live_peak_bytes = Some(self.live_peak_bytes.map_or(v, |prev| prev.max(v)));
                }
            }
        }

        fn finish_and_read_peak(&mut self, wait_limit: Duration) -> Option<u64> {
            self.refresh_cgroup_peak();
            let start = Instant::now();
            loop {
                match self.child.try_wait() {
                    Ok(Some(_)) => break,
                    Ok(None) => {
                        if start.elapsed() >= wait_limit {
                            if let Some(cg) = &self.cgroup_path {
                                let kill_path = Path::new("/sys/fs/cgroup")
                                    .join(cg.trim_start_matches('/'))
                                    .join("cgroup.kill");
                                let _ = fs::write(kill_path, b"1");
                            }
                            let _ = self.child.kill();
                            let _ = self.child.wait();
                            break;
                        }
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
            let exit_peak = self.meta_prefix.as_ref().and_then(|prefix| {
                fs::read_to_string(suffix_path(prefix, ".peak"))
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok())
            });
            match (self.live_peak_bytes, exit_peak) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            }
        }
    }

    fn suffix_path(prefix: &Path, suffix: &str) -> PathBuf {
        let mut os = prefix.as_os_str().to_os_string();
        os.push(suffix);
        PathBuf::from(os)
    }

    // -----------------------------------------------------------------------
    // LSP client over Content-Length framed streams
    // -----------------------------------------------------------------------

    fn read_lsp_frame<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
        let mut content_length: Option<usize> = None;
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader.read_line(&mut line)?;
            if n == 0 {
                return Ok(None);
            }
            let trimmed = line.trim_end_matches(['\r', '\n']);
            if trimmed.is_empty() {
                if content_length.is_some() {
                    break;
                }
                continue;
            }
            if let Some((k, v)) = trimmed.split_once(':')
                && k.trim().eq_ignore_ascii_case("content-length")
            {
                let parsed = v.trim().parse::<usize>().map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "invalid Content-Length")
                })?;
                if parsed > MAX_JSON_BYTES {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Content-Length exceeds limit",
                    ));
                }
                content_length = Some(parsed);
            }
        }
        let len = content_length.ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length header")
        })?;
        let mut body = vec![0u8; len];
        reader.read_exact(&mut body)?;
        let text = String::from_utf8(body)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-utf8 LSP payload"))?;
        Ok(Some(text))
    }

    fn spawn_lsp_reader<R: Read + Send + 'static>(
        reader: R,
    ) -> (Receiver<Result<Json, String>>, JoinHandle<()>) {
        let (tx, rx) = mpsc::channel();
        let handle = thread::spawn(move || {
            let mut br = BufReader::new(reader);
            loop {
                match read_lsp_frame(&mut br) {
                    Ok(Some(raw)) => {
                        let parsed = JsonParser::parse(&raw);
                        if tx.send(parsed).is_err() {
                            break;
                        }
                    }
                    Ok(None) => break,
                    Err(e) => {
                        let _ = tx.send(Err(format!("lsp read error: {e}")));
                        break;
                    }
                }
            }
        });
        (rx, handle)
    }

    fn write_lsp_frame<W: Write>(writer: &mut W, msg: &Json) -> Result<(), String> {
        let body = msg.encode();
        let header = format!("Content-Length: {}\r\n\r\n", body.len());
        writer
            .write_all(header.as_bytes())
            .and_then(|()| writer.write_all(body.as_bytes()))
            .and_then(|()| writer.flush())
            .map_err(|e| format!("lsp write error: {e}"))
    }

    #[derive(Clone, Default)]
    struct DiagRecord {
        version: Option<i64>,
        items: Vec<Json>,
    }

    #[derive(Clone)]
    struct ProgressFrame {
        version: Option<i64>,
        items: Vec<Json>,
    }

    struct LspConn<W: Write> {
        writer: Option<W>,
        rx: Receiver<Result<Json, String>>,
        next_id: i64,
        diagnostics: BTreeMap<String, DiagRecord>,
        progress: BTreeMap<String, Vec<ProgressFrame>>,
        pending_responses: BTreeMap<i64, Json>,
    }

    impl<W: Write> LspConn<W> {
        fn new(writer: W, rx: Receiver<Result<Json, String>>) -> Self {
            Self {
                writer: Some(writer),
                rx,
                next_id: 1,
                diagnostics: BTreeMap::new(),
                progress: BTreeMap::new(),
                pending_responses: BTreeMap::new(),
            }
        }

        fn diags_for(&self, uri: &str) -> DiagRecord {
            self.diagnostics.get(uri).cloned().unwrap_or_default()
        }

        fn progress_for(&self, uri: &str) -> Vec<ProgressFrame> {
            self.progress.get(uri).cloned().unwrap_or_default()
        }

        fn send_notify(&mut self, method: &str, params: Json) -> Result<(), String> {
            let msg = j_obj(vec![
                ("jsonrpc", j_str("2.0")),
                ("method", j_str(method)),
                ("params", params),
            ]);
            let w = self
                .writer
                .as_mut()
                .ok_or_else(|| "lsp writer closed".to_owned())?;
            write_lsp_frame(w, &msg)
        }

        fn send_request_async(&mut self, method: &str, params: Json) -> Result<i64, String> {
            let id = self.next_id;
            self.next_id += 1;
            let msg = j_obj(vec![
                ("jsonrpc", j_str("2.0")),
                ("id", Json::Int(id)),
                ("method", j_str(method)),
                ("params", params),
            ]);
            let w = self
                .writer
                .as_mut()
                .ok_or_else(|| "lsp writer closed".to_owned())?;
            write_lsp_frame(w, &msg)?;
            Ok(id)
        }

        fn handle_incoming(&mut self, msg: Json) {
            if let Some(id) = msg.get("id").and_then(Json::as_i64)
                && (msg.get("result").is_some() || msg.get("error").is_some())
            {
                self.pending_responses.insert(id, msg);
                return;
            }
            let Some(method) = msg.get("method").and_then(Json::as_str) else {
                return;
            };
            match method {
                "textDocument/publishDiagnostics" => {
                    if let Some(params) = msg.get("params")
                        && let Some(uri) = params.get("uri").and_then(Json::as_str)
                        && let Some(diags) = params.get("diagnostics").and_then(Json::as_array)
                    {
                        let version = params.get("version").and_then(Json::as_i64);
                        self.diagnostics.insert(
                            uri.to_owned(),
                            DiagRecord {
                                version,
                                items: diags.to_vec(),
                            },
                        );
                    }
                }
                "$/lean/fileProgress" => {
                    if let Some(params) = msg.get("params")
                        && let Some(td) = params.get("textDocument")
                        && let Some(uri) = td.get("uri").and_then(Json::as_str)
                        && let Some(items) = params.get("processing").and_then(Json::as_array)
                    {
                        let version = td.get("version").and_then(Json::as_i64);
                        let entry = self.progress.entry(uri.to_owned()).or_default();
                        entry.push(ProgressFrame {
                            version,
                            items: items.to_vec(),
                        });
                    }
                }
                _ => {}
            }
        }

        fn wait_response(&mut self, target_id: i64, timeout: Duration) -> Result<Json, String> {
            if let Some(resp) = self.pending_responses.remove(&target_id) {
                return Ok(resp);
            }
            let deadline = Instant::now() + timeout;
            loop {
                let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                    return Err(format!("timed out waiting for response id={target_id}"));
                };
                match self.rx.recv_timeout(rem) {
                    Ok(Ok(msg)) => {
                        self.handle_incoming(msg);
                        if let Some(resp) = self.pending_responses.remove(&target_id) {
                            return Ok(resp);
                        }
                    }
                    Ok(Err(e)) => return Err(e),
                    Err(mpsc::RecvTimeoutError::Timeout) => {
                        return Err(format!("timed out waiting for response id={target_id}"));
                    }
                    Err(mpsc::RecvTimeoutError::Disconnected) => {
                        return Err(format!(
                            "lsp stream closed while waiting for response id={target_id}"
                        ));
                    }
                }
            }
        }

        fn request(
            &mut self,
            method: &str,
            params: Json,
            timeout: Duration,
        ) -> Result<Json, String> {
            let id = self.send_request_async(method, params)?;
            self.wait_response(id, timeout)
        }

        fn initialize(&mut self, timeout: Duration) -> Result<Json, String> {
            let params = j_obj(vec![
                ("processId", Json::Null),
                ("rootUri", Json::Null),
                (
                    "capabilities",
                    j_obj(vec![(
                        "lean",
                        j_obj(vec![
                            ("silentDiagnosticSupport", Json::Bool(true)),
                            ("rpcWireFormat", j_str("v1")),
                        ]),
                    )]),
                ),
            ]);
            let resp = self.request("initialize", params, timeout)?;
            self.send_notify("initialized", j_obj(vec![]))?;
            Ok(resp)
        }

        fn did_open(&mut self, uri: &str, version: i64, text: &str) -> Result<(), String> {
            self.diagnostics.remove(uri);
            self.progress.remove(uri);
            let params = j_obj(vec![
                (
                    "textDocument",
                    j_obj(vec![
                        ("uri", j_str(uri)),
                        ("languageId", j_str("lean4")),
                        ("version", Json::Int(version)),
                        ("text", j_str(text)),
                    ]),
                ),
                ("dependencyBuildMode", j_str("never")),
            ]);
            self.send_notify("textDocument/didOpen", params)
        }

        fn did_change_range(
            &mut self,
            uri: &str,
            version: i64,
            start: (i64, i64),
            end: (i64, i64),
            text: &str,
        ) -> Result<(), String> {
            self.progress.remove(uri);
            let range = j_obj(vec![
                (
                    "start",
                    j_obj(vec![
                        ("line", Json::Int(start.0)),
                        ("character", Json::Int(start.1)),
                    ]),
                ),
                (
                    "end",
                    j_obj(vec![
                        ("line", Json::Int(end.0)),
                        ("character", Json::Int(end.1)),
                    ]),
                ),
            ]);
            let params = j_obj(vec![
                (
                    "textDocument",
                    j_obj(vec![("uri", j_str(uri)), ("version", Json::Int(version))]),
                ),
                (
                    "contentChanges",
                    Json::Array(vec![j_obj(vec![("range", range), ("text", j_str(text))])]),
                ),
            ]);
            self.send_notify("textDocument/didChange", params)
        }

        fn did_close(&mut self, uri: &str) -> Result<(), String> {
            self.send_notify(
                "textDocument/didClose",
                j_obj(vec![("textDocument", j_obj(vec![("uri", j_str(uri))]))]),
            )
        }

        fn wait_for_diagnostics(
            &mut self,
            uri: &str,
            version: i64,
            timeout: Duration,
        ) -> Result<Json, String> {
            self.request(
                "textDocument/waitForDiagnostics",
                j_obj(vec![("uri", j_str(uri)), ("version", Json::Int(version))]),
                timeout,
            )
        }

        fn rpc_connect(&mut self, uri: &str, timeout: Duration) -> Result<Json, String> {
            let resp = self.request(
                "$/lean/rpc/connect",
                j_obj(vec![("uri", j_str(uri))]),
                timeout,
            )?;
            resp.get("result")
                .and_then(|r| r.get("sessionId"))
                .cloned()
                .ok_or_else(|| format!("rpc/connect missing sessionId: {}", resp.encode()))
        }

        fn rpc_call(
            &mut self,
            uri: &str,
            session_id: &Json,
            method: &str,
            line: i64,
            col: i64,
            timeout: Duration,
        ) -> Result<Json, String> {
            let td = j_obj(vec![("uri", j_str(uri))]);
            let pos = j_obj(vec![
                ("line", Json::Int(line)),
                ("character", Json::Int(col)),
            ]);
            let inner = j_obj(vec![
                ("textDocument", td.clone()),
                ("position", pos.clone()),
            ]);
            let params = j_obj(vec![
                ("sessionId", session_id.clone()),
                ("method", j_str(method)),
                ("params", inner),
                ("textDocument", td),
                ("position", pos),
            ]);
            self.request("$/lean/rpc/call", params, timeout)
        }

        fn plain_goal(
            &mut self,
            uri: &str,
            line: i64,
            col: i64,
            timeout: Duration,
        ) -> Result<Json, String> {
            let params = j_obj(vec![
                ("textDocument", j_obj(vec![("uri", j_str(uri))])),
                (
                    "position",
                    j_obj(vec![
                        ("line", Json::Int(line)),
                        ("character", Json::Int(col)),
                    ]),
                ),
            ]);
            self.request("$/lean/plainGoal", params, timeout)
        }

        fn plain_term_goal(
            &mut self,
            uri: &str,
            line: i64,
            col: i64,
            timeout: Duration,
        ) -> Result<Json, String> {
            let params = j_obj(vec![
                ("textDocument", j_obj(vec![("uri", j_str(uri))])),
                (
                    "position",
                    j_obj(vec![
                        ("line", Json::Int(line)),
                        ("character", Json::Int(col)),
                    ]),
                ),
            ]);
            self.request("$/lean/plainTermGoal", params, timeout)
        }

        fn hover(
            &mut self,
            uri: &str,
            line: i64,
            col: i64,
            timeout: Duration,
        ) -> Result<Json, String> {
            let params = j_obj(vec![
                ("textDocument", j_obj(vec![("uri", j_str(uri))])),
                (
                    "position",
                    j_obj(vec![
                        ("line", Json::Int(line)),
                        ("character", Json::Int(col)),
                    ]),
                ),
            ]);
            self.request("textDocument/hover", params, timeout)
        }

        fn close_writer(&mut self) {
            self.writer.take();
        }
    }

    struct ManagedLsp {
        proc: ScopedLaunch,
        conn: LspConn<ChildStdin>,
        reader_handle: Option<JoinHandle<()>>,
        stderr_handle: Option<JoinHandle<Vec<u8>>>,
    }

    impl ManagedLsp {
        fn start_scoped(
            lean_bin: &Path,
            meta_prefix: PathBuf,
            cwd: Option<&Path>,
            env_pairs: &[(&str, String)],
        ) -> Result<Self, String> {
            Self::start_scoped_with_args(lean_bin, &["--server"], meta_prefix, cwd, env_pairs)
        }

        fn start_scoped_with_args(
            lean_bin: &Path,
            args: &[&str],
            meta_prefix: PathBuf,
            cwd: Option<&Path>,
            env_pairs: &[(&str, String)],
        ) -> Result<Self, String> {
            let mut proc = ScopedLaunch::spawn_scoped(meta_prefix, cwd, env_pairs, lean_bin, args)?;
            let stdin = proc
                .child
                .stdin
                .take()
                .ok_or_else(|| "missing stdin".to_owned())?;
            let stdout = proc
                .child
                .stdout
                .take()
                .ok_or_else(|| "missing stdout".to_owned())?;
            let stderr = proc
                .child
                .stderr
                .take()
                .ok_or_else(|| "missing stderr".to_owned())?;
            let (rx, reader_handle) = spawn_lsp_reader(stdout);
            let stderr_handle = spawn_drain_thread(stderr);
            Ok(Self {
                proc,
                conn: LspConn::new(stdin, rx),
                reader_handle: Some(reader_handle),
                stderr_handle: Some(stderr_handle),
            })
        }

        fn start_direct(
            lean_bin: &Path,
            cwd: Option<&Path>,
            env_pairs: &[(&str, String)],
        ) -> Result<Self, String> {
            Self::start_direct_with_args(lean_bin, &["--server"], cwd, env_pairs)
        }

        fn start_direct_with_args(
            lean_bin: &Path,
            args: &[&str],
            cwd: Option<&Path>,
            env_pairs: &[(&str, String)],
        ) -> Result<Self, String> {
            let mut proc = ScopedLaunch::spawn_direct(cwd, env_pairs, lean_bin, args)?;
            let stdin = proc
                .child
                .stdin
                .take()
                .ok_or_else(|| "missing stdin".to_owned())?;
            let stdout = proc
                .child
                .stdout
                .take()
                .ok_or_else(|| "missing stdout".to_owned())?;
            let stderr = proc
                .child
                .stderr
                .take()
                .ok_or_else(|| "missing stderr".to_owned())?;
            let (rx, reader_handle) = spawn_lsp_reader(stdout);
            let stderr_handle = spawn_drain_thread(stderr);
            Ok(Self {
                proc,
                conn: LspConn::new(stdin, rx),
                reader_handle: Some(reader_handle),
                stderr_handle: Some(stderr_handle),
            })
        }

        fn shutdown_and_collect(mut self) -> (Option<u64>, String) {
            self.proc.refresh_cgroup_peak();
            let _ = self
                .conn
                .request("shutdown", Json::Null, Duration::from_secs(5));
            let _ = self.conn.send_notify("exit", Json::Null);
            self.conn.close_writer();
            let peak = self.proc.finish_and_read_peak(Duration::from_secs(5));
            if let Some(h) = self.reader_handle.take() {
                let _ = h.join();
            }
            let stderr = self
                .stderr_handle
                .take()
                .and_then(|h| h.join().ok())
                .map(|b| String::from_utf8_lossy(&b).into_owned())
                .unwrap_or_default();
            (peak, stderr)
        }
    }

    // -----------------------------------------------------------------------
    // Goal flattening helpers for Channel A
    // -----------------------------------------------------------------------

    fn flatten_tagged_text(val: &Json) -> String {
        let mut out = String::new();
        flatten_tagged_text_into(val, &mut out);
        out
    }

    fn flatten_tagged_text_into(val: &Json, out: &mut String) {
        if let Some(s) = val.as_str() {
            out.push_str(s);
            return;
        }
        if let Some(s) = val.get("text").and_then(Json::as_str) {
            out.push_str(s);
            return;
        }
        if let Some(arr) = val.get("append").and_then(Json::as_array) {
            for item in arr {
                flatten_tagged_text_into(item, out);
            }
            return;
        }
        if let Some(arr) = val.get("tag").and_then(Json::as_array)
            && arr.len() >= 2
        {
            flatten_tagged_text_into(&arr[1], out);
        }
    }

    fn flatten_interactive_goal(goal: &Json) -> String {
        let mut out = String::new();
        if let Some(name) = goal.get("userName").and_then(Json::as_str)
            && !name.is_empty()
        {
            let _ = writeln!(out, "case {name}");
        }
        if let Some(hyps) = goal.get("hyps").and_then(Json::as_array) {
            for hyp in hyps {
                let names: Vec<&str> = hyp
                    .get("names")
                    .and_then(Json::as_array)
                    .map(|arr| arr.iter().filter_map(Json::as_str).collect())
                    .unwrap_or_default();
                let ty = hyp.get("type").map(flatten_tagged_text).unwrap_or_default();
                if !names.is_empty() {
                    out.push_str(&names.join(" "));
                    out.push_str(" : ");
                }
                out.push_str(&ty);
                if let Some(val) = hyp.get("val").filter(|v| !v.is_null()) {
                    out.push_str(" := ");
                    out.push_str(&flatten_tagged_text(val));
                }
                out.push('\n');
            }
        }
        let prefix = goal
            .get("goalPrefix")
            .and_then(Json::as_str)
            .unwrap_or("\u{22a2} ");
        out.push_str(prefix);
        if let Some(ty) = goal.get("type") {
            out.push_str(&flatten_tagged_text(ty));
        }
        out
    }

    fn format_lsp_range(r: Option<&Json>) -> String {
        let Some(r) = r else {
            return "none".to_owned();
        };
        let sl = r
            .get("start")
            .and_then(|p| p.get("line"))
            .and_then(Json::as_i64)
            .unwrap_or(-1);
        let sc = r
            .get("start")
            .and_then(|p| p.get("character"))
            .and_then(Json::as_i64)
            .unwrap_or(-1);
        let el = r
            .get("end")
            .and_then(|p| p.get("line"))
            .and_then(Json::as_i64)
            .unwrap_or(-1);
        let ec = r
            .get("end")
            .and_then(|p| p.get("character"))
            .and_then(Json::as_i64)
            .unwrap_or(-1);
        format!("({sl},{sc})..({el},{ec})")
    }

    fn summarize_lsp_diags(rec: &DiagRecord) -> String {
        if rec.items.is_empty() {
            return format!("v={:?} []", rec.version);
        }
        let mut parts = Vec::new();
        for d in &rec.items {
            let sev = d.get("severity").and_then(Json::as_i64).unwrap_or(-1);
            let range = format_lsp_range(d.get("range"));
            let full = format_lsp_range(d.get("fullRange"));
            let silent = d.get("isSilent").and_then(Json::as_bool);
            let tags: Vec<i64> = d
                .get("leanTags")
                .and_then(Json::as_array)
                .map(|a| a.iter().filter_map(Json::as_i64).collect())
                .unwrap_or_default();
            let msg = d.get("message").and_then(Json::as_str).unwrap_or("");
            parts.push(format!(
                "{{sev={sev} range={range} full={full} silent={silent:?} leanTags={tags:?} msg={:?}}}",
                truncate_text(msg, 160)
            ));
        }
        format!("v={:?} [{}]", rec.version, parts.join("; "))
    }

    fn summarize_progress(frames: &[ProgressFrame]) -> String {
        if frames.is_empty() {
            return "[]".to_owned();
        }
        let parts: Vec<String> = frames
            .iter()
            .map(|f| {
                let items: Vec<String> = f
                    .items
                    .iter()
                    .map(|it| {
                        let kind = it.get("kind").and_then(Json::as_i64).unwrap_or(-1);
                        let range = format_lsp_range(it.get("range"));
                        format!("(kind={kind} {range})")
                    })
                    .collect();
                format!("v={:?}:[{}]", f.version, items.join(", "))
            })
            .collect();
        parts.join(" | ")
    }

    fn earliest_progress_start(frames: &[ProgressFrame]) -> Option<(i64, i64)> {
        let mut best: Option<(i64, i64)> = None;
        for f in frames {
            for it in &f.items {
                if let Some(start) = it.get("range").and_then(|r| r.get("start"))
                    && let Some(line) = start.get("line").and_then(Json::as_i64)
                    && let Some(col) = start.get("character").and_then(Json::as_i64)
                {
                    let cur = (line, col);
                    best = Some(best.map_or(cur, |b| b.min(cur)));
                }
            }
        }
        best
    }

    // -----------------------------------------------------------------------
    // REPL client (Channel B)
    // -----------------------------------------------------------------------

    fn spawn_repl_reader<R: Read + Send + 'static>(
        reader: R,
    ) -> (Receiver<Result<Json, String>>, JoinHandle<()>) {
        let (tx, rx) = mpsc::channel();
        let handle = thread::spawn(move || {
            let mut br = BufReader::new(reader);
            let mut buf = String::new();
            let mut line = String::new();
            let mut depth: i32 = 0;
            let mut in_str = false;
            let mut escaped = false;
            let mut started = false;
            loop {
                line.clear();
                match br.read_line(&mut line) {
                    Ok(0) => {
                        let trimmed = buf.trim();
                        if !trimmed.is_empty() {
                            let _ = tx.send(JsonParser::parse(trimmed));
                        }
                        break;
                    }
                    Ok(_) => {
                        if !started && line.trim().is_empty() {
                            continue;
                        }
                        for ch in line.chars() {
                            if in_str {
                                if escaped {
                                    escaped = false;
                                } else if ch == '\\' {
                                    escaped = true;
                                } else if ch == '"' {
                                    in_str = false;
                                }
                            } else {
                                match ch {
                                    '"' => in_str = true,
                                    '{' | '[' => {
                                        depth += 1;
                                        started = true;
                                    }
                                    '}' | ']' => {
                                        depth -= 1;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        buf.push_str(&line);
                        if started && depth <= 0 && !in_str {
                            let trimmed = buf.trim();
                            if !trimmed.is_empty() && tx.send(JsonParser::parse(trimmed)).is_err() {
                                break;
                            }
                            buf.clear();
                            depth = 0;
                            started = false;
                        }
                    }
                    Err(e) => {
                        let _ = tx.send(Err(format!("repl read error: {e}")));
                        break;
                    }
                }
            }
        });
        (rx, handle)
    }

    struct ManagedRepl {
        proc: ScopedLaunch,
        stdin: Option<ChildStdin>,
        rx: Receiver<Result<Json, String>>,
        reader_handle: Option<JoinHandle<()>>,
        stderr_handle: Option<JoinHandle<Vec<u8>>>,
    }

    impl ManagedRepl {
        fn start_scoped(
            repl_bin: &Path,
            meta_prefix: PathBuf,
            cwd: &Path,
            env_pairs: &[(&str, String)],
        ) -> Result<Self, String> {
            let mut proc =
                ScopedLaunch::spawn_scoped(meta_prefix, Some(cwd), env_pairs, repl_bin, &[])?;
            let stdin = proc
                .child
                .stdin
                .take()
                .ok_or_else(|| "missing repl stdin".to_owned())?;
            let stdout = proc
                .child
                .stdout
                .take()
                .ok_or_else(|| "missing repl stdout".to_owned())?;
            let stderr = proc
                .child
                .stderr
                .take()
                .ok_or_else(|| "missing repl stderr".to_owned())?;
            let (rx, reader_handle) = spawn_repl_reader(stdout);
            let stderr_handle = spawn_drain_thread(stderr);
            Ok(Self {
                proc,
                stdin: Some(stdin),
                rx,
                reader_handle: Some(reader_handle),
                stderr_handle: Some(stderr_handle),
            })
        }

        fn send_and_recv(&mut self, req: &Json, timeout: Duration) -> Result<Json, String> {
            let payload = format!("{}\n\n", req.encode());
            let w = self
                .stdin
                .as_mut()
                .ok_or_else(|| "repl stdin closed".to_owned())?;
            w.write_all(payload.as_bytes())
                .and_then(|()| w.flush())
                .map_err(|e| format!("repl write error: {e}"))?;
            match self.rx.recv_timeout(timeout) {
                Ok(res) => res,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    Err("timed out waiting for repl response".to_owned())
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    Err("repl closed stdout before replying".to_owned())
                }
            }
        }

        fn shutdown_and_collect(mut self) -> (Option<u64>, String) {
            self.proc.refresh_cgroup_peak();
            self.stdin.take();
            let peak = self.proc.finish_and_read_peak(Duration::from_secs(5));
            if let Some(h) = self.reader_handle.take() {
                let _ = h.join();
            }
            let stderr = self
                .stderr_handle
                .take()
                .and_then(|h| h.join().ok())
                .map(|b| String::from_utf8_lossy(&b).into_owned())
                .unwrap_or_default();
            (peak, stderr)
        }
    }

    // -----------------------------------------------------------------------
    // Frozen 10-sample corpus (Init only, no Mathlib)
    // -----------------------------------------------------------------------

    struct CorpusSample {
        name: &'static str,
        source: &'static str,
        primary_pos: (i64, i64),
        secondary_pos: Option<(i64, i64)>,
    }

    fn corpus_samples() -> Vec<CorpusSample> {
        vec![
            CorpusSample {
                name: "tactic_induction",
                source: FAIR_EDIT_UNIT2_V1,
                primary_pos: (4, 4),
                secondary_pos: Some((2, 15)),
            },
            CorpusSample {
                name: "let_and_inst",
                source: "theorem with_let_inst [Inhabited \u{03b1}] (x y : \u{03b1}) : x = x := by\n  let z : Nat := 42\n  have h : z = 42 := rfl\n  rfl\n",
                primary_pos: (3, 2),
                secondary_pos: None,
            },
            CorpusSample {
                name: "conv_goal",
                source: "theorem conv_demo (n : Nat) : n + 0 = n := by\n  conv =>\n    lhs\n    rw [Nat.add_zero]\n",
                primary_pos: (3, 4),
                secondary_pos: None,
            },
            CorpusSample {
                name: "term_mode",
                source: "def term_demo (n : Nat) : Nat := n + 1\n",
                primary_pos: (0, 33),
                secondary_pos: Some((0, 35)),
            },
            CorpusSample {
                name: "no_goal_blank",
                source: "\ntheorem ok : True := trivial\n",
                primary_pos: (0, 0),
                secondary_pos: None,
            },
            CorpusSample {
                name: "sorry_warning",
                source: "theorem uses_sorry : True := by\n  sorry\n",
                primary_pos: (1, 2),
                secondary_pos: None,
            },
            CorpusSample {
                name: "unsolved_goals",
                source: "theorem incomplete (n : Nat) : n + 0 = n := by\n  skip\n",
                primary_pos: (1, 2),
                secondary_pos: None,
            },
            CorpusSample {
                name: "goals_accomplished",
                source: "theorem done_proof : True := by\n  trivial\n",
                primary_pos: (1, 2),
                secondary_pos: Some((1, 9)),
            },
            CorpusSample {
                name: "unicode_astral",
                source: "def \u{1d53d} := Nat\ndef \u{2115}_a\u{0301} (x : \u{1d53d}) : \u{1d53d} := x\ntheorem bad_uni : \u{1d53d} := \"not_a_nat\"\n",
                primary_pos: (2, 24),
                secondary_pos: Some((1, 10)),
            },
            CorpusSample {
                name: "import_fatal",
                source: "import NonExistentKrinoModule99999\ntheorem t : True := trivial\n",
                primary_pos: (1, 0),
                secondary_pos: None,
            },
        ]
    }

    // -----------------------------------------------------------------------
    // Section 1: Channel comparison (Channel A, Channel B, lean --json)
    // -----------------------------------------------------------------------

    fn clean_lean_env(
        tc_dir: &Path,
        tmp_dir: &Path,
        no_lake: &Path,
    ) -> Vec<(&'static str, String)> {
        vec![
            ("PATH", "/usr/bin:/bin".to_owned()),
            ("TMPDIR", tmp_dir.to_string_lossy().into_owned()),
            ("LEAN_SYSROOT", tc_dir.to_string_lossy().into_owned()),
            ("LEAN_NUM_THREADS", "2".to_owned()),
            ("LAKE", no_lake.to_string_lossy().into_owned()),
        ]
    }

    fn run_section_1(
        tc_dir: &Path,
        lean_bin: &Path,
        lake_bin: &Path,
        suite_start: Instant,
        report: &mut Report,
    ) {
        let _ = writeln!(report, "\n## section_6_channel_comparison");
        let Ok(work) = ProbeDir::new("sec6_chan") else {
            let _ = writeln!(report, "error: failed creating temp dir");
            return;
        };
        let corpus_dir = work.join("corpus");
        if let Err(e) = fs::create_dir_all(&corpus_dir) {
            let _ = writeln!(report, "error: failed creating corpus dir: {e}");
            return;
        }
        let samples = corpus_samples();
        let mut sample_paths = Vec::new();
        for s in &samples {
            let p = corpus_dir.join(format!("{}.lean", s.name));
            if let Err(e) = fs::write(&p, s.source) {
                let _ = writeln!(report, "error: failed writing {}: {e}", s.name);
                return;
            }
            sample_paths.push(p);
        }

        // --- Reference: lean --json ---
        let ref_diags = run_lean_json_reference(
            tc_dir,
            lean_bin,
            work.path(),
            &samples,
            &sample_paths,
            report,
        );

        // --- Channel A: lean --server + RPC (3 timed runs, single-doc + 10-doc) ---
        let mut chan_a_primary_goals: BTreeMap<String, Option<Vec<String>>> = BTreeMap::new();
        if suite_start.elapsed() < SUITE_BUDGET {
            chan_a_primary_goals = run_channel_a(
                tc_dir,
                lean_bin,
                work.path(),
                &samples,
                &sample_paths,
                &ref_diags,
                report,
            );
        } else {
            let _ = writeln!(
                report,
                "\n### channel_a_lean_server_rpc\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }

        // --- Channel B: leanprover-community/repl (LAST so build never starves earlier probes) ---
        if suite_start.elapsed() < SUITE_BUDGET {
            run_channel_b(
                tc_dir,
                lake_bin,
                work.path(),
                &samples,
                &sample_paths,
                &chan_a_primary_goals,
                report,
            );
        } else {
            let _ = writeln!(
                report,
                "\n### channel_b_repl\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
    }

    fn run_lean_json_reference(
        tc_dir: &Path,
        lean_bin: &Path,
        tmp_dir: &Path,
        samples: &[CorpusSample],
        sample_paths: &[PathBuf],
        report: &mut Report,
    ) -> BTreeMap<String, (Vec<Json>, Vec<Json>)> {
        let _ = writeln!(report, "\n### reference_lean_json");
        let mut by_sample: BTreeMap<String, (Vec<Json>, Vec<Json>)> = BTreeMap::new();
        for (s, path) in samples.iter().zip(sample_paths.iter()) {
            let mut cmd = Command::new(lean_bin);
            cmd.arg("--json").arg(path);
            cmd.env_clear();
            cmd.env("PATH", "/usr/bin:/bin")
                .env("TMPDIR", tmp_dir)
                .env("LEAN_SYSROOT", tc_dir)
                .env("LEAN_NUM_THREADS", "2");
            match run_command_timeout(cmd, STEP_TIMEOUT) {
                Ok(out) => {
                    let mut normal = Vec::new();
                    let mut silent = Vec::new();
                    for line in out.stdout.lines() {
                        let trimmed = line.trim();
                        if trimmed.is_empty() {
                            continue;
                        }
                        if let Ok(val) = JsonParser::parse(trimmed) {
                            let is_silent =
                                val.get("isSilent").and_then(Json::as_bool).unwrap_or(false)
                                    || val.get("kind").and_then(Json::as_str)
                                        == Some("goalsAccomplished");
                            if is_silent {
                                silent.push(val);
                            } else {
                                normal.push(val);
                            }
                        }
                    }
                    let _ = writeln!(
                        report,
                        "ref_json sample={} exit={:?} ms={} normal_count={} silent_count={} normal={} silent={}",
                        s.name,
                        out.exit_code,
                        out.elapsed_ms,
                        normal.len(),
                        silent.len(),
                        summarize_lean_json_diags(&normal),
                        summarize_lean_json_diags(&silent)
                    );
                    by_sample.insert(s.name.to_owned(), (normal, silent));
                }
                Err(e) => {
                    let _ = writeln!(report, "ref_json sample={} error={e}", s.name);
                }
            }
        }
        by_sample
    }

    fn summarize_lean_json_diags(diags: &[Json]) -> String {
        if diags.is_empty() {
            return "[]".to_owned();
        }
        let mut parts = Vec::new();
        for d in diags {
            let sev = d.get("severity").and_then(Json::as_str).unwrap_or("?");
            let pl = d
                .get("pos")
                .and_then(|p| p.get("line"))
                .and_then(Json::as_i64)
                .unwrap_or(-1);
            let pc = d
                .get("pos")
                .and_then(|p| p.get("column"))
                .and_then(Json::as_i64)
                .unwrap_or(-1);
            let el = d
                .get("endPos")
                .and_then(|p| p.get("line"))
                .and_then(Json::as_i64)
                .unwrap_or(-1);
            let ec = d
                .get("endPos")
                .and_then(|p| p.get("column"))
                .and_then(Json::as_i64)
                .unwrap_or(-1);
            let kind = d.get("kind").and_then(Json::as_str).unwrap_or("");
            let is_silent = d.get("isSilent").and_then(Json::as_bool);
            let data = d.get("data").and_then(Json::as_str).unwrap_or("");
            parts.push(format!(
                "{{sev={sev} pos=({pl},{pc}) end=({el},{ec}) kind={kind:?} silent={is_silent:?} data={:?}}}",
                truncate_text(data, 160)
            ));
        }
        parts.join("; ")
    }

    fn run_channel_a(
        tc_dir: &Path,
        lean_bin: &Path,
        work_dir: &Path,
        samples: &[CorpusSample],
        sample_paths: &[PathBuf],
        ref_diags: &BTreeMap<String, (Vec<Json>, Vec<Json>)>,
        report: &mut Report,
    ) -> BTreeMap<String, Option<Vec<String>>> {
        let _ = writeln!(report, "\n### channel_a_lean_server_rpc");
        let no_lake = work_dir.join("no-lake");
        let env_pairs = clean_lean_env(tc_dir, work_dir, &no_lake);
        let mut primary_goals_by_sample: BTreeMap<String, Option<Vec<String>>> = BTreeMap::new();

        // --- Part A1: Fair single-document runs (3 runs) ---
        // Measures cold start (init + first minimal doc), single-document memory
        // peak (matching single-problem usage), and apples-to-apples single edit
        // to goal latency under both default reportDelayMs (200ms) and -Dserver.reportDelayMs=0.
        let cold_doc_path = work_dir.join("chan_a_cold_minimal.lean");
        let _ = fs::write(&cold_doc_path, COLD_MINIMAL_SRC);
        let cold_uri = file_uri(&cold_doc_path);

        let fair_doc_v1 = format!("{FAIR_EDIT_BASE_UNIT}{FAIR_EDIT_UNIT2_V1}");
        let fair_doc_path = work_dir.join("chan_a_fair_edit.lean");
        let _ = fs::write(&fair_doc_path, &fair_doc_v1);
        let fair_uri = file_uri(&fair_doc_path);

        let mut cold_init_ms = Vec::new();
        let mut cold_first_min_ms = Vec::new();
        let mut single_edit_default_ms = Vec::new();
        let mut single_edit_delay0_ms = Vec::new();
        let mut single_doc_peaks = Vec::new();
        let mut single_doc_delay0_peaks = Vec::new();

        for run_idx in 0..3usize {
            let meta_prefix = work_dir.join(format!("chan_a_single_{run_idx}"));
            let t_cold = Instant::now();
            let mut lsp = match ManagedLsp::start_scoped(lean_bin, meta_prefix, None, &env_pairs) {
                Ok(l) => l,
                Err(e) => {
                    let _ = writeln!(report, "channel_a_single run={run_idx} start_error={e}");
                    continue;
                }
            };
            if let Err(e) = lsp.conn.initialize(STEP_TIMEOUT) {
                let _ = writeln!(report, "channel_a_single run={run_idx} init_error={e}");
                let _ = lsp.shutdown_and_collect();
                continue;
            }
            cold_init_ms.push(t_cold.elapsed().as_millis());
            if lsp.conn.did_open(&cold_uri, 1, COLD_MINIMAL_SRC).is_ok()
                && lsp
                    .conn
                    .wait_for_diagnostics(&cold_uri, 1, STEP_TIMEOUT)
                    .is_ok()
            {
                cold_first_min_ms.push(t_cold.elapsed().as_millis());
            }
            let _ = lsp.conn.did_close(&cold_uri);
            let _ = lsp.shutdown_and_collect();

            // Fresh scoped single-document servers: default reportDelayMs (200ms) and delay=0
            for (is_delay0, args, edit_vec, peak_vec, tag) in [
                (
                    false,
                    &["--server"][..],
                    &mut single_edit_default_ms,
                    &mut single_doc_peaks,
                    "default",
                ),
                (
                    true,
                    &["--server", "-Dserver.reportDelayMs=0"][..],
                    &mut single_edit_delay0_ms,
                    &mut single_doc_delay0_peaks,
                    "delay0",
                ),
            ] {
                let edit_meta = work_dir.join(format!("chan_a_fair_{tag}_{run_idx}"));
                let mut edit_lsp = match ManagedLsp::start_scoped_with_args(
                    lean_bin, args, edit_meta, None, &env_pairs,
                ) {
                    Ok(l) => l,
                    Err(e) => {
                        let _ =
                            writeln!(report, "channel_a_fair_{tag} run={run_idx} start_error={e}");
                        continue;
                    }
                };
                if let Err(e) = edit_lsp.conn.initialize(STEP_TIMEOUT) {
                    let _ = writeln!(report, "channel_a_fair_{tag} run={run_idx} init_error={e}");
                    let _ = edit_lsp.shutdown_and_collect();
                    continue;
                }
                if edit_lsp.conn.did_open(&fair_uri, 1, &fair_doc_v1).is_ok()
                    && edit_lsp
                        .conn
                        .wait_for_diagnostics(&fair_uri, 1, STEP_TIMEOUT)
                        .is_ok()
                    && let Ok(sid) = edit_lsp.conn.rpc_connect(&fair_uri, STEP_TIMEOUT)
                {
                    let t_edit = Instant::now();
                    // Replace line 5 (`    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]`, 53 chars)
                    // with two lines matching FAIR_EDIT_UNIT2_V2.
                    if edit_lsp
                        .conn
                        .did_change_range(
                            &fair_uri,
                            2,
                            (5, 0),
                            (5, 53),
                            "    have _ := shared_base\n    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]",
                        )
                        .is_ok()
                        && edit_lsp
                            .conn
                            .wait_for_diagnostics(&fair_uri, 2, STEP_TIMEOUT)
                            .is_ok()
                    {
                        let goal_resp = edit_lsp.conn.rpc_call(
                            &fair_uri,
                            &sid,
                            "Lean.Widget.getInteractiveGoals",
                            6,
                            4,
                            STEP_TIMEOUT,
                        );
                        edit_vec.push(t_edit.elapsed().as_millis());
                        if run_idx == 0 && !is_delay0 {
                            let goals_flat: Option<Vec<String>> = goal_resp
                                .as_ref()
                                .ok()
                                .and_then(|r| r.get("result"))
                                .and_then(|r| r.get("goals"))
                                .and_then(Json::as_array)
                                .map(|arr| arr.iter().map(flatten_interactive_goal).collect());
                            let _ = writeln!(
                                report,
                                "channel_a fair_edit_sample run=0 pos=(6,4) goals={goals_flat:?} diags={}",
                                summarize_lsp_diags(&edit_lsp.conn.diags_for(&fair_uri)),
                            );
                        }
                    }
                }
                let (single_peak, _) = edit_lsp.shutdown_and_collect();
                peak_vec.push(single_peak);
            }
        }

        // --- Part A2: 10-sample corpus runs (3 runs) ---
        let mut open_ms = Vec::new();
        let mut goals_ms = Vec::new();
        let mut ten_doc_peaks = Vec::new();

        for run_idx in 0..3usize {
            let meta_prefix = work_dir.join(format!("chan_a_10doc_{run_idx}"));
            let mut lsp = match ManagedLsp::start_scoped(lean_bin, meta_prefix, None, &env_pairs) {
                Ok(l) => l,
                Err(e) => {
                    let _ = writeln!(report, "channel_a run={run_idx} start_error={e}");
                    continue;
                }
            };
            let init_resp = match lsp.conn.initialize(STEP_TIMEOUT) {
                Ok(r) => r,
                Err(e) => {
                    let _ = writeln!(report, "channel_a run={run_idx} init_error={e}");
                    let _ = lsp.shutdown_and_collect();
                    continue;
                }
            };

            if run_idx == 0 {
                let caps = init_resp
                    .get("result")
                    .and_then(|r| r.get("capabilities"))
                    .cloned()
                    .unwrap_or(Json::Null);
                let has_pos_enc = caps.get("positionEncoding").is_some();
                let _ = writeln!(
                    report,
                    "channel_a server_capabilities has_positionEncoding={has_pos_enc} raw={}",
                    truncate_text(&caps.encode(), 2000)
                );
            }

            let t_open = Instant::now();
            for (s, path) in samples.iter().zip(sample_paths.iter()) {
                let uri = file_uri(path);
                if let Err(e) = lsp.conn.did_open(&uri, 1, s.source) {
                    let _ = writeln!(
                        report,
                        "channel_a run={run_idx} did_open {} err={e}",
                        s.name
                    );
                    continue;
                }
                if let Err(e) = lsp.conn.wait_for_diagnostics(&uri, 1, STEP_TIMEOUT) {
                    let _ = writeln!(
                        report,
                        "channel_a run={run_idx} wait_diag {} err={e}",
                        s.name
                    );
                }
            }
            open_ms.push(t_open.elapsed().as_millis());

            let t_goals = Instant::now();
            for (s, path) in samples.iter().zip(sample_paths.iter()) {
                let uri = file_uri(path);
                let session = lsp.conn.rpc_connect(&uri, STEP_TIMEOUT);
                let (line, col) = s.primary_pos;
                let ig = match &session {
                    Ok(sid) => Some(lsp.conn.rpc_call(
                        &uri,
                        sid,
                        "Lean.Widget.getInteractiveGoals",
                        line,
                        col,
                        STEP_TIMEOUT,
                    )),
                    Err(_) => None,
                };
                let itg = match &session {
                    Ok(sid) => Some(lsp.conn.rpc_call(
                        &uri,
                        sid,
                        "Lean.Widget.getInteractiveTermGoal",
                        line,
                        col,
                        STEP_TIMEOUT,
                    )),
                    Err(_) => None,
                };
                let pg = lsp.conn.plain_goal(&uri, line, col, STEP_TIMEOUT);
                let ptg = lsp.conn.plain_term_goal(&uri, line, col, STEP_TIMEOUT);

                if run_idx == 0 {
                    let ig_flat: Option<Vec<String>> = ig
                        .as_ref()
                        .and_then(|r| r.as_ref().ok())
                        .and_then(|resp| resp.get("result"))
                        .and_then(|res| {
                            if res.is_null() {
                                None
                            } else {
                                res.get("goals")
                                    .and_then(Json::as_array)
                                    .map(|arr| arr.iter().map(flatten_interactive_goal).collect())
                            }
                        });
                    primary_goals_by_sample.insert(s.name.to_owned(), ig_flat);
                    report_channel_a_sample(
                        s,
                        &uri,
                        &mut lsp.conn,
                        session.as_ref(),
                        ig.as_ref(),
                        itg.as_ref(),
                        &pg,
                        &ptg,
                        ref_diags.get(s.name),
                        report,
                    );
                }
            }
            goals_ms.push(t_goals.elapsed().as_millis());

            // On run 0 only, test $/lean/rpc/keepAlive, $/lean/rpc/release, and $/cancelRequest
            if run_idx == 0 {
                test_rpc_lifecycle_and_cancel(&mut lsp.conn, work_dir, &sample_paths[0], report);
            }

            let (peak, stderr) = lsp.shutdown_and_collect();
            ten_doc_peaks.push(peak);
            if run_idx == 0 && !stderr.trim().is_empty() {
                let _ = writeln!(
                    report,
                    "channel_a run=0 stderr={:?}",
                    truncate_text(stderr.trim(), 500)
                );
            }
        }

        let _ = writeln!(
            report,
            "channel_a_timings cold_init={} cold_first_minimal={} single_edit_default={} single_edit_delay0={} open_10={} goals_10={} single_doc_memory_peak={} single_doc_delay0_memory_peak={} ten_docs_memory_peak={}",
            format_stats_ms(&cold_init_ms),
            format_stats_ms(&cold_first_min_ms),
            format_stats_ms(&single_edit_default_ms),
            format_stats_ms(&single_edit_delay0_ms),
            format_stats_ms(&open_ms),
            format_stats_ms(&goals_ms),
            format_stats_bytes(&single_doc_peaks),
            format_stats_bytes(&single_doc_delay0_peaks),
            format_stats_bytes(&ten_doc_peaks),
        );
        primary_goals_by_sample
    }

    #[allow(clippy::too_many_arguments)]
    fn report_channel_a_sample(
        s: &CorpusSample,
        uri: &str,
        conn: &mut LspConn<ChildStdin>,
        session: Result<&Json, &String>,
        ig: Option<&Result<Json, String>>,
        itg: Option<&Result<Json, String>>,
        pg: &Result<Json, String>,
        ptg: &Result<Json, String>,
        ref_diag: Option<&(Vec<Json>, Vec<Json>)>,
        report: &mut Report,
    ) {
        let diags = conn.diags_for(uri);
        let prog = conn.progress_for(uri);
        let lsp_normal: Vec<&Json> = diags
            .items
            .iter()
            .filter(|d| !d.get("isSilent").and_then(Json::as_bool).unwrap_or(false))
            .collect();
        let lsp_silent: Vec<&Json> = diags
            .items
            .iter()
            .filter(|d| d.get("isSilent").and_then(Json::as_bool).unwrap_or(false))
            .collect();

        let ref_counts = ref_diag.map_or_else(
            || "ref=n/a".to_owned(),
            |(n, si)| format!("ref_normal={} ref_silent={}", n.len(), si.len()),
        );

        let ig_goals_flat: Option<Vec<String>> = ig
            .and_then(|r| r.as_ref().ok())
            .and_then(|resp| resp.get("result"))
            .and_then(|res| {
                if res.is_null() {
                    None
                } else {
                    res.get("goals")
                        .and_then(Json::as_array)
                        .map(|arr| arr.iter().map(flatten_interactive_goal).collect())
                }
            });
        let pg_goals: Option<Vec<String>> = pg
            .as_ref()
            .ok()
            .and_then(|resp| resp.get("result"))
            .and_then(|res| {
                if res.is_null() {
                    None
                } else {
                    res.get("goals").and_then(Json::as_array).map(|arr| {
                        arr.iter()
                            .filter_map(Json::as_str)
                            .map(str::to_owned)
                            .collect()
                    })
                }
            });
        let goals_equal = ig_goals_flat == pg_goals;

        let _ = writeln!(
            report,
            "channel_a sample={} pos={:?} lsp_normal={} lsp_silent={} {ref_counts} goals_exact_match={goals_equal}",
            s.name,
            s.primary_pos,
            lsp_normal.len(),
            lsp_silent.len(),
        );
        let _ = writeln!(
            report,
            "  diags={} progress={}",
            summarize_lsp_diags(&diags),
            summarize_progress(&prog),
        );
        let _ = writeln!(report, "  ig_flat={ig_goals_flat:?} pg_goals={pg_goals:?}");

        // Detailed checks per sample requirements
        if s.name == "let_and_inst"
            && let Some(Ok(resp)) = ig
            && let Some(goals) = resp
                .get("result")
                .and_then(|r| r.get("goals"))
                .and_then(Json::as_array)
            && let Some(first_goal) = goals.first()
            && let Some(hyps) = first_goal.get("hyps").and_then(Json::as_array)
        {
            let mut hyp_desc = Vec::new();
            for h in hyps {
                let names: Vec<&str> = h
                    .get("names")
                    .and_then(Json::as_array)
                    .map(|a| a.iter().filter_map(Json::as_str).collect())
                    .unwrap_or_default();
                let ty = h.get("type").map(flatten_tagged_text).unwrap_or_default();
                let val = h
                    .get("val")
                    .filter(|v| !v.is_null())
                    .map(flatten_tagged_text);
                let is_inst = h.get("isInstance").and_then(Json::as_bool);
                let is_type = h.get("isType").and_then(Json::as_bool);
                hyp_desc.push(format!(
                    "{{names={names:?} ty={ty:?} val={val:?} isInstance={is_inst:?} isType={is_type:?}}}"
                ));
            }
            let _ = writeln!(report, "  let_and_inst_hyps={}", hyp_desc.join(", "));
        }

        if s.name == "conv_goal"
            && let Some(Ok(resp)) = ig
            && let Some(goals) = resp
                .get("result")
                .and_then(|r| r.get("goals"))
                .and_then(Json::as_array)
        {
            let prefixes: Vec<Option<&str>> = goals
                .iter()
                .map(|g| g.get("goalPrefix").and_then(Json::as_str))
                .collect();
            let _ = writeln!(report, "  conv_goal_prefixes={prefixes:?}");
        }

        if s.name == "term_mode" || s.name == "no_goal_blank" || s.name == "unicode_astral" {
            let itg_summary = match itg {
                Some(Ok(resp)) => {
                    let res = resp.get("result").cloned().unwrap_or(Json::Null);
                    if res.is_null() {
                        "null".to_owned()
                    } else {
                        let ty = res.get("type").map(flatten_tagged_text).unwrap_or_default();
                        let range = format_lsp_range(res.get("range"));
                        format!("type={ty:?} range={range}")
                    }
                }
                Some(Err(e)) => format!("err={e}"),
                None => "none".to_owned(),
            };
            let ptg_summary = match ptg {
                Ok(resp) => {
                    let res = resp.get("result").cloned().unwrap_or(Json::Null);
                    if res.is_null() {
                        "null".to_owned()
                    } else {
                        let goal = res.get("goal").and_then(Json::as_str).unwrap_or("");
                        let range = format_lsp_range(res.get("range"));
                        format!("goal={goal:?} range={range}")
                    }
                }
                Err(e) => format!("err={e}"),
            };
            let _ = writeln!(
                report,
                "  term_goal itg=({itg_summary}) ptg=({ptg_summary})"
            );
        }

        if let Some((sl, sc)) = s.secondary_pos {
            let sec_pg = conn
                .plain_goal(uri, sl, sc, STEP_TIMEOUT)
                .map(|r| r.get("result").cloned().unwrap_or(Json::Null).encode())
                .unwrap_or_else(|e| format!("err:{e}"));
            let sec_ptg = conn
                .plain_term_goal(uri, sl, sc, STEP_TIMEOUT)
                .map(|r| r.get("result").cloned().unwrap_or(Json::Null).encode())
                .unwrap_or_else(|e| format!("err:{e}"));
            let sec_ig = match session {
                Ok(sid) => conn
                    .rpc_call(
                        uri,
                        sid,
                        "Lean.Widget.getInteractiveGoals",
                        sl,
                        sc,
                        STEP_TIMEOUT,
                    )
                    .map(|r| {
                        let res = r.get("result").cloned().unwrap_or(Json::Null);
                        if res.is_null() {
                            "null".to_owned()
                        } else {
                            let cnt = res
                                .get("goals")
                                .and_then(Json::as_array)
                                .map_or(0, <[Json]>::len);
                            format!("goals_count={cnt}")
                        }
                    })
                    .unwrap_or_else(|e| format!("err:{e}")),
                Err(e) => format!("no_session:{e}"),
            };
            let _ = writeln!(
                report,
                "  secondary_pos=({sl},{sc}) ig=({sec_ig}) pg={} ptg={}",
                truncate_text(&sec_pg, 240),
                truncate_text(&sec_ptg, 240),
            );
        }
    }

    fn collect_rpc_refs(val: &Json, out: &mut Vec<Json>) {
        match val {
            Json::Object(map) => {
                if map.len() == 1 && (map.contains_key("__rpcref") || map.contains_key("p")) {
                    out.push(val.clone());
                    return;
                }
                for v in map.values() {
                    collect_rpc_refs(v, out);
                }
            }
            Json::Array(items) => {
                for item in items {
                    collect_rpc_refs(item, out);
                }
            }
            _ => {}
        }
    }

    fn test_rpc_lifecycle_and_cancel(
        conn: &mut LspConn<ChildStdin>,
        work_dir: &Path,
        sample_path: &Path,
        report: &mut Report,
    ) {
        let uri = file_uri(sample_path);
        match conn.rpc_connect(&uri, STEP_TIMEOUT) {
            Ok(sid) => {
                let first_call = conn.rpc_call(
                    &uri,
                    &sid,
                    "Lean.Widget.getInteractiveGoals",
                    4,
                    4,
                    STEP_TIMEOUT,
                );
                let mut all_refs = Vec::new();
                if let Ok(resp) = &first_call
                    && let Some(res) = resp.get("result")
                {
                    collect_rpc_refs(res, &mut all_refs);
                }
                let rpc_ref = first_call
                    .as_ref()
                    .ok()
                    .and_then(|r| r.get("result"))
                    .and_then(|r| r.get("goals"))
                    .and_then(Json::as_array)
                    .and_then(|a| a.first())
                    .and_then(|g| g.get("ctx"))
                    .cloned();
                let keepalive_res = conn.send_notify(
                    "$/lean/rpc/keepAlive",
                    j_obj(vec![("uri", j_str(&uri)), ("sessionId", sid.clone())]),
                );
                let release_res = if !all_refs.is_empty() {
                    conn.send_notify(
                        "$/lean/rpc/release",
                        j_obj(vec![
                            ("uri", j_str(&uri)),
                            ("sessionId", sid.clone()),
                            ("refs", Json::Array(all_refs.clone())),
                        ]),
                    )
                } else {
                    Ok(())
                };
                let after_call = conn.rpc_call(
                    &uri,
                    &sid,
                    "Lean.Widget.getInteractiveGoals",
                    4,
                    4,
                    STEP_TIMEOUT,
                );
                let after_ok = after_call
                    .as_ref()
                    .is_ok_and(|r| r.get("error").is_none() && r.get("result").is_some());
                let _ = writeln!(
                    report,
                    "channel_a rpc_lifecycle session_id={} ctx_ref={} total_refs={} keepAlive_ok={} release_ok={} post_call_ok={}",
                    sid.encode(),
                    rpc_ref
                        .as_ref()
                        .map_or_else(|| "none".to_owned(), Json::encode),
                    all_refs.len(),
                    keepalive_res.is_ok(),
                    release_res.is_ok(),
                    after_ok,
                );
            }
            Err(e) => {
                let _ = writeln!(report, "channel_a rpc_lifecycle connect_error={e}");
            }
        }

        // $/cancelRequest probe on a slow elaboration file
        let cancel_path = work_dir.join("cancel_probe.lean");
        let cancel_src = "import Lean\nopen Lean Elab Command in\nrun_cmd do\n  IO.sleep 2000\ntheorem after_sleep : True := trivial\n";
        let _ = fs::write(&cancel_path, cancel_src);
        let cancel_uri = file_uri(&cancel_path);
        if let Err(e) = conn.did_open(&cancel_uri, 1, cancel_src) {
            let _ = writeln!(report, "channel_a cancel_probe open_err={e}");
            return;
        }
        match conn.send_request_async(
            "textDocument/waitForDiagnostics",
            j_obj(vec![("uri", j_str(&cancel_uri)), ("version", Json::Int(1))]),
        ) {
            Ok(req_id) => {
                thread::sleep(Duration::from_millis(120));
                let t_cancel = Instant::now();
                let _ = conn.send_notify("$/cancelRequest", j_obj(vec![("id", Json::Int(req_id))]));
                let resp = conn.wait_response(req_id, Duration::from_secs(10));
                let dt_ms = t_cancel.elapsed().as_millis();
                match resp {
                    Ok(r) => {
                        let _ = writeln!(
                            report,
                            "channel_a cancel_request elapsed_ms={dt_ms} response={}",
                            truncate_text(&r.encode(), 400)
                        );
                    }
                    Err(e) => {
                        let _ = writeln!(
                            report,
                            "channel_a cancel_request elapsed_ms={dt_ms} err={e}"
                        );
                    }
                }
            }
            Err(e) => {
                let _ = writeln!(report, "channel_a cancel_request send_err={e}");
            }
        }
        let _ = conn.did_close(&cancel_uri);
    }

    fn clone_and_build_repl(
        label: &str,
        commit: &str,
        tc_dir: &Path,
        lake_bin: &Path,
        parent: &Path,
        report: &mut Report,
    ) -> Option<(PathBuf, PathBuf)> {
        let repo_dir = parent.join(format!("repl_{label}"));
        let home_dir = parent.join(format!("home_{label}"));
        let _ = fs::create_dir_all(&repo_dir);
        let _ = fs::create_dir_all(&home_dir);

        let mut init_cmd = Command::new("git");
        init_cmd.args(["init", "-q"]).current_dir(&repo_dir);
        if let Err(e) = run_command_timeout(init_cmd, GIT_TIMEOUT) {
            let _ = writeln!(report, "channel_b build label={label} git_init_err={e}");
            return None;
        }
        let mut remote_cmd = Command::new("git");
        remote_cmd
            .args(["remote", "add", "origin", REPL_REPO_URL])
            .current_dir(&repo_dir);
        let _ = run_command_timeout(remote_cmd, GIT_TIMEOUT);

        let mut fetch_cmd = Command::new("git");
        fetch_cmd
            .args(["fetch", "--depth", "1", "origin", commit])
            .current_dir(&repo_dir);
        let fetch_out = run_command_timeout(fetch_cmd, GIT_TIMEOUT);
        let fetched_ok = fetch_out
            .as_ref()
            .is_ok_and(|o| !o.timed_out && o.exit_code == Some(0));

        if !fetched_ok {
            let _ = writeln!(
                report,
                "channel_b build label={label} shallow_fetch_failed={:?}, trying full clone",
                fetch_out.as_ref().map(|o| (
                    o.exit_code,
                    o.timed_out,
                    truncate_text(&o.stderr, 300)
                ))
            );
            let _ = fs::remove_dir_all(&repo_dir);
            let mut clone_cmd = Command::new("git");
            clone_cmd.args(["clone", "--no-checkout", REPL_REPO_URL]);
            clone_cmd.arg(&repo_dir);
            match run_command_timeout(clone_cmd, GIT_TIMEOUT) {
                Ok(o) if !o.timed_out && o.exit_code == Some(0) => {}
                other => {
                    let _ = writeln!(
                        report,
                        "channel_b build label={label} clone_failed={:?}",
                        other.map(|o| (o.exit_code, o.timed_out, truncate_text(&o.stderr, 300)))
                    );
                    return None;
                }
            }
            let mut co_cmd = Command::new("git");
            co_cmd
                .args(["checkout", "--detach", commit])
                .current_dir(&repo_dir);
            let _ = run_command_timeout(co_cmd, GIT_TIMEOUT);
        } else {
            let mut co_cmd = Command::new("git");
            co_cmd
                .args(["checkout", "--detach", "FETCH_HEAD"])
                .current_dir(&repo_dir);
            let _ = run_command_timeout(co_cmd, GIT_TIMEOUT);
        }

        let mut rev_cmd = Command::new("git");
        rev_cmd.args(["rev-parse", "HEAD"]).current_dir(&repo_dir);
        let head = run_command_timeout(rev_cmd, GIT_TIMEOUT)
            .map(|o| o.stdout.trim().to_owned())
            .unwrap_or_else(|e| format!("err:{e}"));
        if head != commit {
            let _ = writeln!(
                report,
                "channel_b build label={label} commit_mismatch expected={commit} actual={head} -- skipped build"
            );
            return None;
        }
        let tc_file = fs::read_to_string(repo_dir.join("lean-toolchain"))
            .unwrap_or_else(|_| "<missing>".to_owned());

        let path_env = format!("{}:/usr/bin:/bin", tc_dir.join("bin").display());
        let mut build_cmd = Command::new(lake_bin);
        build_cmd.args(["build", "repl"]).current_dir(&repo_dir);
        build_cmd.env_clear();
        build_cmd
            .env("PATH", &path_env)
            .env("LEAN_SYSROOT", tc_dir)
            .env("TMPDIR", parent)
            .env("HOME", &home_dir);

        match run_command_timeout(build_cmd, REPL_BUILD_TIMEOUT) {
            Ok(out) => {
                let bin = repo_dir.join(".lake/build/bin/repl");
                let bin_exists = bin.is_file();
                let _ = writeln!(
                    report,
                    "channel_b build label={label} expected_commit={commit} head={head} lean_toolchain={:?} exit={:?} timed_out={} ms={} bin_exists={bin_exists}",
                    tc_file.trim(),
                    out.exit_code,
                    out.timed_out,
                    out.elapsed_ms,
                );
                if !bin_exists || out.exit_code != Some(0) {
                    let _ = writeln!(
                        report,
                        "  build_stdout={:?}",
                        truncate_text(out.stdout.trim(), 1200)
                    );
                    let _ = writeln!(
                        report,
                        "  build_stderr={:?}",
                        truncate_text(out.stderr.trim(), 1200)
                    );
                    None
                } else {
                    Some((repo_dir, bin))
                }
            }
            Err(e) => {
                let _ = writeln!(report, "channel_b build label={label} spawn_err={e}");
                None
            }
        }
    }

    fn run_channel_b(
        tc_dir: &Path,
        lake_bin: &Path,
        work_dir: &Path,
        samples: &[CorpusSample],
        sample_paths: &[PathBuf],
        chan_a_primary_goals: &BTreeMap<String, Option<Vec<String>>>,
        report: &mut Report,
    ) {
        let _ = writeln!(report, "\n### channel_b_repl");
        let built_tag = clone_and_build_repl(
            "v4_37_0",
            REPL_TAG_COMMIT,
            tc_dir,
            lake_bin,
            work_dir,
            report,
        );
        let chosen = if let Some(b) = built_tag {
            let _ = writeln!(
                report,
                "channel_b build label=master skipped: v4_37_0 tag built cleanly"
            );
            Some(("v4_37_0", b))
        } else {
            clone_and_build_repl(
                "master",
                REPL_MASTER_COMMIT,
                tc_dir,
                lake_bin,
                work_dir,
                report,
            )
            .map(|b| ("master", b))
        };

        let Some((chosen_label, (repo_dir, repl_bin))) = chosen else {
            let _ = writeln!(
                report,
                "channel_b benchmark skipped: neither v4.37.0 nor master built with pinned Lean toolchain"
            );
            return;
        };

        let _ = writeln!(
            report,
            "channel_b benchmarking built binary label={chosen_label}"
        );
        let home_dir = work_dir.join("repl_run_home");
        let _ = fs::create_dir_all(&home_dir);
        let path_env = format!("{}:/usr/bin:/bin", tc_dir.join("bin").display());
        let env_pairs = vec![
            ("PATH", path_env),
            ("LEAN_SYSROOT", tc_dir.to_string_lossy().into_owned()),
            ("TMPDIR", work_dir.to_string_lossy().into_owned()),
            ("HOME", home_dir.to_string_lossy().into_owned()),
            ("LEAN_NUM_THREADS", "2".to_owned()),
        ];

        // --- Part B1: Fair standalone single-problem runs (3 fresh scoped processes) ---
        // Mirrors Channel A single-doc exactly: ONLY the same 2-unit problem + 1 edit.
        let mut single_edit_goal_ms = Vec::new();
        let mut single_prob_peaks = Vec::new();
        for run_idx in 0..3usize {
            let meta_prefix = work_dir.join(format!("chan_b_single_{run_idx}"));
            let mut repl =
                match ManagedRepl::start_scoped(&repl_bin, meta_prefix, &repo_dir, &env_pairs) {
                    Ok(r) => r,
                    Err(e) => {
                        let _ = writeln!(report, "channel_b_single run={run_idx} start_err={e}");
                        continue;
                    }
                };
            let base = repl.send_and_recv(
                &j_obj(vec![("cmd", j_str(FAIR_EDIT_BASE_UNIT))]),
                STEP_TIMEOUT,
            );
            if let Ok(base_resp) = &base
                && let Some(base_env) = base_resp.get("env").and_then(Json::as_i64)
            {
                let _ = repl.send_and_recv(
                    &j_obj(vec![
                        ("cmd", j_str(FAIR_EDIT_UNIT2_V1)),
                        ("env", Json::Int(base_env)),
                        ("allTactics", Json::Bool(true)),
                    ]),
                    STEP_TIMEOUT,
                );
                let t_edit = Instant::now();
                let edit_resp = repl.send_and_recv(
                    &j_obj(vec![
                        ("cmd", j_str(FAIR_EDIT_UNIT2_V2)),
                        ("env", Json::Int(base_env)),
                        ("allTactics", Json::Bool(true)),
                    ]),
                    STEP_TIMEOUT,
                );
                if edit_resp.is_ok() {
                    single_edit_goal_ms.push(t_edit.elapsed().as_millis());
                }
                if run_idx == 0 {
                    report_repl_resp("fair_edit_v2", "add_assoc_ind", &edit_resp, report);
                }
            }
            let (peak, _) = repl.shutdown_and_collect();
            single_prob_peaks.push(peak);
        }

        // --- Part B2: Cold start + 10-sample sequential corpus runs (3 runs) ---
        let mut cold_first_min_ms = Vec::new();
        let mut cmd_mode_ms = Vec::new();
        let mut file_mode_ms = Vec::new();
        let mut ten_seq_peaks = Vec::new();

        let mut cmp_equal = 0usize;
        let mut cmp_mismatch = 0usize;
        let mut cmp_b_missing = 0usize;

        for run_idx in 0..3usize {
            let meta_prefix = work_dir.join(format!("chan_b_10seq_{run_idx}"));
            let t_cold = Instant::now();
            let mut repl =
                match ManagedRepl::start_scoped(&repl_bin, meta_prefix, &repo_dir, &env_pairs) {
                    Ok(r) => r,
                    Err(e) => {
                        let _ = writeln!(report, "channel_b run={run_idx} start_err={e}");
                        continue;
                    }
                };

            // Cold start to first minimal command reply
            let cold_resp =
                repl.send_and_recv(&j_obj(vec![("cmd", j_str(COLD_MINIMAL_SRC))]), STEP_TIMEOUT);
            if cold_resp.is_ok() {
                cold_first_min_ms.push(t_cold.elapsed().as_millis());
            } else if run_idx == 0 {
                let _ = writeln!(report, "channel_b cold_minimal err={cold_resp:?}");
            }

            let t_cmd = Instant::now();
            for s in samples {
                let req = j_obj(vec![
                    ("cmd", j_str(s.source)),
                    ("allTactics", Json::Bool(true)),
                ]);
                let resp = repl.send_and_recv(&req, STEP_TIMEOUT);
                if run_idx == 0 {
                    report_repl_resp("cmd_mode", s.name, &resp, report);
                    if s.name == "import_fatal" {
                        let _ = writeln!(
                            report,
                            "channel_b import_fatal_full_raw mode=cmd_mode resp={}",
                            resp.as_ref()
                                .map_or_else(|e| format!("err:{e}"), Json::encode)
                        );
                    }
                    // Compare Channel B goal string against Channel A at s.primary_pos.
                    let a_goal = chan_a_primary_goals.get(s.name).and_then(Option::as_ref);
                    if let Some(a_goals) = a_goal {
                        let a_joined = a_goals.join("\n\n");
                        let target_line = s.primary_pos.0 + 1;
                        let target_col = s.primary_pos.1;
                        let b_goal = resp
                            .as_ref()
                            .ok()
                            .and_then(|v| v.get("tactics"))
                            .and_then(Json::as_array)
                            .and_then(|arr| {
                                arr.iter().find(|t| {
                                    t.get("pos")
                                        .and_then(|p| p.get("line"))
                                        .and_then(Json::as_i64)
                                        == Some(target_line)
                                        && t.get("pos")
                                            .and_then(|p| p.get("column"))
                                            .and_then(Json::as_i64)
                                            == Some(target_col)
                                })
                            })
                            .and_then(|t| t.get("goals"))
                            .and_then(Json::as_str);
                        match b_goal {
                            Some(bg) if bg == a_joined => {
                                cmp_equal += 1;
                                let _ = writeln!(
                                    report,
                                    "goal_cmp_a_vs_b sample={} pos={:?} status=exact_match",
                                    s.name, s.primary_pos
                                );
                            }
                            Some(bg) => {
                                cmp_mismatch += 1;
                                let _ = writeln!(
                                    report,
                                    "goal_cmp_a_vs_b sample={} pos={:?} status=mismatch a={a_joined:?} b={bg:?}",
                                    s.name, s.primary_pos
                                );
                            }
                            None => {
                                cmp_b_missing += 1;
                                let _ = writeln!(
                                    report,
                                    "goal_cmp_a_vs_b sample={} pos={:?} status=channel_b_missing a={a_joined:?}",
                                    s.name, s.primary_pos
                                );
                            }
                        }
                    } else {
                        let _ = writeln!(
                            report,
                            "goal_cmp_a_vs_b sample={} pos={:?} status=no_tactic_goal_on_a (b_tactics={})",
                            s.name,
                            s.primary_pos,
                            resp.as_ref()
                                .ok()
                                .and_then(|v| v.get("tactics"))
                                .and_then(Json::as_array)
                                .map_or(0, <[Json]>::len)
                        );
                    }
                }
            }
            cmd_mode_ms.push(t_cmd.elapsed().as_millis());

            let t_file = Instant::now();
            for (s, path) in samples.iter().zip(sample_paths.iter()) {
                let req = j_obj(vec![
                    ("path", j_str(path.to_string_lossy().into_owned())),
                    ("allTactics", Json::Bool(true)),
                ]);
                let resp = repl.send_and_recv(&req, STEP_TIMEOUT);
                if run_idx == 0 {
                    report_repl_resp("file_mode", s.name, &resp, report);
                    if s.name == "import_fatal" {
                        let _ = writeln!(
                            report,
                            "channel_b import_fatal_full_raw mode=file_mode resp={}",
                            resp.as_ref()
                                .map_or_else(|e| format!("err:{e}"), Json::encode)
                        );
                    }
                }
            }
            file_mode_ms.push(t_file.elapsed().as_millis());

            let (peak, stderr) = repl.shutdown_and_collect();
            ten_seq_peaks.push(peak);
            if run_idx == 0 && !stderr.trim().is_empty() {
                let _ = writeln!(
                    report,
                    "channel_b run=0 stderr={:?}",
                    truncate_text(stderr.trim(), 500)
                );
            }
        }

        // Dedicated fresh REPL run of import_fatal as the very first command (no prior env)
        if let Some(imp_path) = sample_paths
            .iter()
            .zip(samples.iter())
            .find_map(|(p, s)| (s.name == "import_fatal").then_some(p))
            && let Ok(mut fresh_repl) = ManagedRepl::start_scoped(
                &repl_bin,
                work_dir.join("chan_b_import_fatal_fresh"),
                &repo_dir,
                &env_pairs,
            )
        {
            let r_file = fresh_repl.send_and_recv(
                &j_obj(vec![
                    ("path", j_str(imp_path.to_string_lossy().into_owned())),
                    ("allTactics", Json::Bool(true)),
                ]),
                STEP_TIMEOUT,
            );
            let (_, stderr) = fresh_repl.shutdown_and_collect();
            let _ = writeln!(
                report,
                "channel_b import_fatal_fresh_first_file resp={} stderr={:?}",
                r_file
                    .as_ref()
                    .map_or_else(|e| format!("err:{e}"), Json::encode),
                truncate_text(stderr.trim(), 500)
            );
        }

        let _ = writeln!(
            report,
            "goal_cmp_a_vs_b_summary exact_match={cmp_equal} mismatch={cmp_mismatch} channel_b_missing={cmp_b_missing}"
        );
        let _ = writeln!(
            report,
            "channel_b_timings cold_first_minimal={} single_edit_to_goal={} cmd_mode_10={} file_mode_10={} single_problem_memory_peak={} ten_samples_seq_memory_peak={}",
            format_stats_ms(&cold_first_min_ms),
            format_stats_ms(&single_edit_goal_ms),
            format_stats_ms(&cmd_mode_ms),
            format_stats_ms(&file_mode_ms),
            format_stats_bytes(&single_prob_peaks),
            format_stats_bytes(&ten_seq_peaks),
        );
    }

    fn report_repl_resp(
        mode: &str,
        sample: &str,
        resp: &Result<Json, String>,
        report: &mut Report,
    ) {
        match resp {
            Ok(val) => {
                let keys: Vec<&str> = val
                    .as_object()
                    .map(|m| m.keys().map(String::as_str).collect())
                    .unwrap_or_default();
                let tactics = val.get("tactics").and_then(Json::as_array);
                let first_tactic_keys: Vec<&str> = tactics
                    .and_then(|a| a.first())
                    .and_then(Json::as_object)
                    .map(|m| m.keys().map(String::as_str).collect())
                    .unwrap_or_default();
                let _ = writeln!(
                    report,
                    "channel_b mode={mode} sample={sample} keys={keys:?} tactics_count={} first_tactic_keys={first_tactic_keys:?} raw={}",
                    tactics.map_or(0, <[Json]>::len),
                    truncate_text(&val.encode(), 600),
                );
            }
            Err(e) => {
                let _ = writeln!(report, "channel_b mode={mode} sample={sample} err={e}");
            }
        }
    }

    // -----------------------------------------------------------------------
    // Section 2: Watchdog setsid + cgroup.kill teardown via HostBackend
    // -----------------------------------------------------------------------

    struct ProcInfo {
        pid: u32,
        ppid: i64,
        pgrp: i64,
        sid: i64,
        state: String,
        cgroup: String,
        cmdline: String,
    }

    fn read_proc_info(pid: u32) -> Option<ProcInfo> {
        let stat = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
        let (_, rest) = stat.rsplit_once(')')?;
        let mut fields = rest.split_whitespace();
        let state = fields.next()?.to_owned();
        let ppid = fields.next()?.parse::<i64>().ok()?;
        let pgrp = fields.next()?.parse::<i64>().ok()?;
        let sid = fields.next()?.parse::<i64>().ok()?;
        let cgroup = fs::read_to_string(format!("/proc/{pid}/cgroup"))
            .unwrap_or_default()
            .lines()
            .find_map(|l| l.strip_prefix("0::"))
            .unwrap_or("")
            .to_owned();
        let raw_cmd = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
        let cmdline = raw_cmd
            .split(|b| *b == 0)
            .filter(|s| !s.is_empty())
            .map(|s| String::from_utf8_lossy(s).into_owned())
            .collect::<Vec<_>>()
            .join(" ");
        Some(ProcInfo {
            pid,
            ppid,
            pgrp,
            sid,
            state,
            cgroup,
            cmdline,
        })
    }

    fn check_pid_dead_esrch(pid: u32) -> String {
        let proc_exists = Path::new(&format!("/proc/{pid}/stat")).exists();
        let mut cmd = Command::new("/bin/kill");
        cmd.args(["-0", &pid.to_string()]);
        let kill_res = match run_command_timeout(cmd, Duration::from_secs(5)) {
            Ok(out) => format!("exit={:?} stderr={:?}", out.exit_code, out.stderr.trim()),
            Err(e) => format!("err={e}"),
        };
        format!("pid={pid} proc_stat_exists={proc_exists} kill0=({kill_res})")
    }

    fn run_section_2(tc_dir: &Path, lean_bin: &Path, report: &mut Report) {
        let _ = writeln!(report, "\n## section_1_watchdog_setsid_cgroup_kill");
        let Ok(work) = ProbeDir::new("sec2") else {
            let _ = writeln!(report, "error: failed creating temp dir");
            return;
        };
        let in_fifo = work.join("in.fifo");
        let out_fifo = work.join("out.fifo");
        for fifo in [&in_fifo, &out_fifo] {
            let mut mk = Command::new("mkfifo");
            mk.arg(fifo);
            match run_command_timeout(mk, Duration::from_secs(5)) {
                Ok(o) if o.exit_code == Some(0) => {}
                other => {
                    let _ = writeln!(
                        report,
                        "error: mkfifo {} failed: {:?}",
                        fifo.display(),
                        other.map(|o| (o.exit_code, o.stderr))
                    );
                    return;
                }
            }
        }

        let Ok(in_rw) = OpenOptions::new().read(true).write(true).open(&in_fifo) else {
            let _ = writeln!(report, "error: failed opening in.fifo O_RDWR");
            return;
        };
        let Ok(out_keepalive) = OpenOptions::new().read(true).write(true).open(&out_fifo) else {
            let _ = writeln!(report, "error: failed opening out.fifo O_RDWR");
            return;
        };
        let Ok(out_reader) = File::open(&out_fifo) else {
            let _ = writeln!(report, "error: failed opening out.fifo for read");
            return;
        };
        let (rx, reader_handle) = spawn_lsp_reader(out_reader);

        let clock = ManualClock::new(10);
        let limits = OutputLimits::new(StreamLimit::new(64 * 1024), 64, 512, 32, 512, 100);
        let lean_str = lean_bin.to_string_lossy().into_owned();
        let in_str = in_fifo.to_string_lossy().into_owned();
        let out_str = out_fifo.to_string_lossy().into_owned();
        let sysroot = tc_dir.to_string_lossy().into_owned();
        let no_lake = work.join("no-lake").to_string_lossy().into_owned();

        let backend = match HostBackend::new(
            clock.fork(),
            HostBackendConfig::new(CgroupPolicy::RequireSystemdUserScope, limits),
            move |_| {
                HostCommandSpec::new("/bin/sh")
                    .with_args([
                        "-c",
                        "exec \"$1\" --server < \"$2\" > \"$3\"",
                        "krino-wd",
                        &lean_str,
                        &in_str,
                        &out_str,
                    ])
                    .with_forward_budget_args(false)
                    .with_parse_sideband_report(false)
                    .with_extra_env([
                        ("LEAN_SYSROOT", sysroot.as_str()),
                        ("LAKE", no_lake.as_str()),
                    ])
            },
        ) {
            Ok(b) => b,
            Err(e) => {
                let _ = writeln!(
                    report,
                    "error: HostBackend RequireSystemdUserScope failed: {e}"
                );
                drop(out_keepalive);
                drop(in_rw);
                let _ = reader_handle.join();
                return;
            }
        };

        let mut layer = JobLayer::new(backend, clock.clone());
        let session = match layer.open_session() {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(report, "error: open_session failed: {e:?}");
                drop(out_keepalive);
                drop(in_rw);
                let _ = reader_handle.join();
                return;
            }
        };
        let budget = JobBudget::new(2, 200).with_memory_limits(None, Some(2 * 1024 * 1024 * 1024));
        let job = match layer.submit_single(
            JobSpec::single(session, Versions::new(1, 0, 0)),
            WorkerRoleConfig::Compile(CompileRoleConfig::document_default()),
            budget,
            SnapshotDigest::zero(),
        ) {
            Ok(j) => j,
            Err(e) => {
                let _ = writeln!(report, "error: submit_single failed: {e:?}");
                drop(out_keepalive);
                drop(in_rw);
                let _ = reader_handle.join();
                return;
            }
        };

        let deadline = Instant::now() + Duration::from_secs(15);
        while Instant::now() < deadline {
            let _ = layer.poll_backend();
            if layer.machine().phase(job) == Some(JobPhase::Running)
                && layer
                    .backend()
                    .record(job)
                    .and_then(|r| r.scope_path.as_deref())
                    .is_some()
            {
                break;
            }
            let _ = layer.wait_one_event();
        }
        let scope_path = layer
            .backend()
            .record(job)
            .and_then(|r| r.scope_path.clone());
        let _ = writeln!(
            report,
            "host_backend phase={:?} scope_path={scope_path:?}",
            layer.machine().phase(job)
        );

        let mut conn = LspConn::new(in_rw, rx);
        let init_ok = conn.initialize(STEP_TIMEOUT);
        // Server now holds out.fifo write end; drop our keepalive so EOF propagates on kill.
        drop(out_keepalive);
        let _ = writeln!(report, "lsp_initialize ok={}", init_ok.is_ok());

        let wd_file = work.join("wd_unit.lean");
        let wd_src = "theorem wd_ok : True := by\n  trivial\n";
        let _ = fs::write(&wd_file, wd_src);
        let wd_uri = file_uri(&wd_file);
        let _ = conn.did_open(&wd_uri, 1, wd_src);
        let diag_wait = conn.wait_for_diagnostics(&wd_uri, 1, STEP_TIMEOUT);
        let _ = writeln!(
            report,
            "lsp_wait_diagnostics ok={} diags={}",
            diag_wait.is_ok(),
            summarize_lsp_diags(&conn.diags_for(&wd_uri))
        );

        let mut watchdog_info: Option<ProcInfo> = None;
        let mut worker_info: Option<ProcInfo> = None;
        if let Some(ref sp) = scope_path {
            let procs_raw =
                fs::read_to_string(Path::new(sp).join("cgroup.procs")).unwrap_or_default();
            let pids: Vec<u32> = procs_raw
                .lines()
                .filter_map(|l| l.trim().parse::<u32>().ok())
                .collect();
            let _ = writeln!(report, "scope_pids_before_kill={pids:?}");
            for pid in pids {
                if let Some(info) = read_proc_info(pid) {
                    let _ = writeln!(
                        report,
                        "  proc pid={} ppid={} pgrp={} sid={} state={} cg={} cmd={:?}",
                        info.pid,
                        info.ppid,
                        info.pgrp,
                        info.sid,
                        info.state,
                        info.cgroup,
                        truncate_text(&info.cmdline, 200)
                    );
                    if info.cmdline.contains("--worker") && worker_info.is_none() {
                        worker_info = Some(info);
                    } else if info.cmdline.contains("--server")
                        && !info.cmdline.contains("/bin/sh")
                        && watchdog_info.is_none()
                    {
                        watchdog_info = Some(info);
                    }
                }
            }
        }

        if let (Some(wd), Some(wk)) = (&watchdog_info, &worker_info) {
            let _ = writeln!(
                report,
                "setsid_check watchdog_pid={} watchdog_sid={} worker_pid={} worker_sid={} sid_differs={} same_cgroup={}",
                wd.pid,
                wd.sid,
                wk.pid,
                wk.sid,
                wd.sid != wk.sid,
                wd.cgroup == wk.cgroup
            );
        } else {
            let _ = writeln!(
                report,
                "setsid_check incomplete watchdog_found={} worker_found={}",
                watchdog_info.is_some(),
                worker_info.is_some()
            );
        }

        // Force-kill via HostBackend (cancel + grace expiry -> cgroup.kill)
        let ack = layer.cancel(job, CancelReason::UserStop);
        clock.advance_ns(200);
        layer.tick_clock();
        let kill_deadline = Instant::now() + Duration::from_secs(15);
        while layer.terminal(job).is_none() && Instant::now() < kill_deadline {
            let _ = layer.poll_backend();
            if layer.terminal(job).is_none() {
                let _ = layer.wait_one_event();
            }
        }

        let terminal = layer.terminal(job);
        let rec = layer.backend().record(job).cloned();
        let _ = writeln!(
            report,
            "teardown cancel_ack={ack:?} ack_requested={} terminal={terminal:?} killed={:?} teardown_scope={:?} teardown_note={:?} mem_enforcement={:?}",
            ack == CancelAck::Requested,
            rec.as_ref().map(|r| r.stop_timeline.killed),
            rec.as_ref().map(|r| r.teardown_scope),
            rec.as_ref().and_then(|r| r.teardown_note.as_deref()),
            rec.as_ref().map(|r| &r.memory_enforcement),
        );

        if let Some(wk) = &worker_info {
            let _ = writeln!(report, "worker_after_kill {}", check_pid_dead_esrch(wk.pid));
        }
        if let Some(wd) = &watchdog_info {
            let _ = writeln!(
                report,
                "watchdog_after_kill {}",
                check_pid_dead_esrch(wd.pid)
            );
        }
        if let Some(ref sp) = scope_path {
            let procs_path = Path::new(sp).join("cgroup.procs");
            let procs_state = match fs::read_to_string(&procs_path) {
                Ok(content) => {
                    let empty = content.lines().all(|l| l.trim().is_empty());
                    format!("present empty={empty} content={:?}", content.trim())
                }
                Err(e) => format!(
                    "gone_or_unreadable kind={:?} raw_os={:?}",
                    e.kind(),
                    e.raw_os_error()
                ),
            };
            let _ = writeln!(report, "cgroup_procs_after_kill {procs_state}");
        }

        conn.close_writer();
        let remaining = layer.shutdown();
        let _ = writeln!(report, "layer_shutdown_remaining={}", remaining.len());
        let _ = reader_handle.join();
    }

    // -----------------------------------------------------------------------
    // Section 3: Blocking `lake setup-file` with ancestor `lakefile.lean`
    // -----------------------------------------------------------------------

    fn run_section_3(tc_dir: &Path, lean_bin: &Path, lake_bin: &Path, report: &mut Report) {
        let _ = writeln!(report, "\n## section_2_lake_setup_file_blocking");
        let Ok(work) = ProbeDir::new("sec3") else {
            let _ = writeln!(report, "error: failed creating temp dir");
            return;
        };
        let anc_dir = work.join("anc");
        let sub_dir = anc_dir.join("sub");
        if let Err(e) = fs::create_dir_all(&sub_dir) {
            let _ = writeln!(report, "error: create_dir_all failed: {e}");
            return;
        }
        let sentinel = anc_dir.join("lake_ran.sentinel");
        let sentinel_escaped = sentinel
            .to_string_lossy()
            .replace('\\', "\\\\")
            .replace('"', "\\\"");
        let lakefile_src = format!(
            "import Lake\nopen Lake DSL\nopen Lean Elab Command in\nrun_cmd do\n  IO.FS.writeFile (System.FilePath.mk \"{sentinel_escaped}\") \"lake-executed\\n\"\npackage probe_pkg\n"
        );
        let unit_src = "theorem unit_ok : True := by\n  trivial\n";
        let same_unit_path = anc_dir.join("unit_same.lean");
        let sub_unit_path = sub_dir.join("unit.lean");
        let _ = fs::write(anc_dir.join("lakefile.lean"), &lakefile_src);
        let _ = fs::write(&same_unit_path, unit_src);
        let _ = fs::write(&sub_unit_path, unit_src);
        let same_unit_uri = file_uri(&same_unit_path);
        let sub_unit_uri = file_uri(&sub_unit_path);

        let path_with_tc = format!("{}:/usr/bin:/bin", tc_dir.join("bin").display());
        let home_dir = work.join("lake_home");
        let _ = fs::create_dir_all(&home_dir);
        let env_no_lake_var = vec![
            ("PATH", path_with_tc.clone()),
            ("HOME", home_dir.to_string_lossy().into_owned()),
            ("TMPDIR", work.path().to_string_lossy().into_owned()),
            ("LEAN_SYSROOT", tc_dir.to_string_lossy().into_owned()),
            ("LEAN_NUM_THREADS", "2".to_owned()),
        ];
        let no_such_lake = work.join("no-such-lake");
        let env_fake_lake = vec![
            ("PATH", "/usr/bin:/bin".to_owned()),
            ("HOME", home_dir.to_string_lossy().into_owned()),
            ("TMPDIR", work.path().to_string_lossy().into_owned()),
            ("LEAN_SYSROOT", tc_dir.to_string_lossy().into_owned()),
            ("LEAN_NUM_THREADS", "2".to_owned()),
            ("LAKE", no_such_lake.to_string_lossy().into_owned()),
        ];

        // Direct diagnostic: run `lake setup-file` in anc_dir so we confirm the sentinel works.
        let _ = fs::remove_file(&sentinel);
        let mut direct_lake = Command::new(lake_bin);
        direct_lake
            .args([
                "setup-file",
                "unit_same.lean",
                "-",
                "--no-build",
                "--no-cache",
            ])
            .current_dir(&anc_dir)
            .env_clear();
        for (k, v) in &env_no_lake_var {
            direct_lake.env(k, v);
        }
        match run_command_timeout(direct_lake, STEP_TIMEOUT) {
            Ok(out) => {
                let _ = writeln!(
                    report,
                    "direct_lake_setup_file_diag sentinel_exists={} exit={:?} ms={} stdout={:?} stderr={:?}",
                    sentinel.exists(),
                    out.exit_code,
                    out.elapsed_ms,
                    truncate_text(out.stdout.trim(), 400),
                    truncate_text(out.stderr.trim(), 400),
                );
            }
            Err(e) => {
                let _ = writeln!(report, "direct_lake_setup_file_diag err={e}");
            }
        }

        // (a') POSITIVE CONTROL: cwd == anc_dir (contains lakefile.lean), file:// URI, default lake -> sentinel MUST appear.
        let _ = fs::remove_file(&sentinel);
        run_lake_case(
            "case_a_prime_same_dir_default_lake",
            lean_bin,
            &anc_dir,
            &env_no_lake_var,
            &same_unit_uri,
            unit_src,
            &sentinel,
            false,
            report,
        );

        // (b') Same dir + file:// URI + LAKE=<nonexistent> -> sentinel MUST NOT appear.
        let _ = fs::remove_file(&sentinel);
        run_lake_case(
            "case_b_prime_same_dir_blocked_lake",
            lean_bin,
            &anc_dir,
            &env_fake_lake,
            &same_unit_uri,
            unit_src,
            &sentinel,
            false,
            report,
        );

        // (c') Same dir + untitled:problem-1 URI + default lake -> sentinel MUST NOT appear.
        let _ = fs::remove_file(&sentinel);
        run_lake_case(
            "case_c_prime_same_dir_untitled_uri",
            lean_bin,
            &anc_dir,
            &env_no_lake_var,
            "untitled:problem-1",
            unit_src,
            &sentinel,
            true,
            report,
        );

        // (a_ancestor) Subdir cwd with ancestor lakefile.lean: separate fact (default lake does not walk up).
        let _ = fs::remove_file(&sentinel);
        run_lake_case(
            "case_a_ancestor_subdir_no_trigger",
            lean_bin,
            &sub_dir,
            &env_no_lake_var,
            &sub_unit_uri,
            unit_src,
            &sentinel,
            false,
            report,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn run_lake_case(
        label: &str,
        lean_bin: &Path,
        cwd: &Path,
        env_pairs: &[(&str, String)],
        uri: &str,
        text: &str,
        sentinel: &Path,
        check_rpc: bool,
        report: &mut Report,
    ) {
        let mut lsp = match ManagedLsp::start_direct(lean_bin, Some(cwd), env_pairs) {
            Ok(l) => l,
            Err(e) => {
                let _ = writeln!(report, "{label} start_err={e}");
                return;
            }
        };
        if let Err(e) = lsp.conn.initialize(STEP_TIMEOUT) {
            let _ = writeln!(report, "{label} init_err={e}");
            let _ = lsp.shutdown_and_collect();
            return;
        }
        let _ = lsp.conn.did_open(uri, 1, text);
        let wait_res = lsp.conn.wait_for_diagnostics(uri, 1, STEP_TIMEOUT);
        let diags = lsp.conn.diags_for(uri);
        let prog = lsp.conn.progress_for(uri);
        let pg = lsp.conn.plain_goal(uri, 1, 2, STEP_TIMEOUT);
        let rpc_ig = if check_rpc {
            match lsp.conn.rpc_connect(uri, STEP_TIMEOUT) {
                Ok(sid) => Some(lsp.conn.rpc_call(
                    uri,
                    &sid,
                    "Lean.Widget.getInteractiveGoals",
                    1,
                    2,
                    STEP_TIMEOUT,
                )),
                Err(e) => Some(Err(e)),
            }
        } else {
            None
        };
        let pub_diag_received = lsp.conn.diagnostics.contains_key(uri);
        let sentinel_exists = sentinel.exists();
        let (_, stderr) = lsp.shutdown_and_collect();

        let _ = writeln!(
            report,
            "{label} sentinel_exists={sentinel_exists} wait_ok={} pub_diag_received={pub_diag_received} progress_count={} plain_goal={} rpc_ig={} diags={} progress={} stderr={:?}",
            wait_res.is_ok(),
            prog.len(),
            pg.as_ref()
                .map_or_else(|e| format!("err:{e}"), |v| truncate_text(&v.encode(), 240)),
            rpc_ig.as_ref().map_or_else(
                || "skipped".to_owned(),
                |r| r
                    .as_ref()
                    .map_or_else(|e| format!("err:{e}"), |v| truncate_text(&v.encode(), 240)),
            ),
            summarize_lsp_diags(&diags),
            summarize_progress(&prog),
            truncate_text(stderr.trim(), 300),
        );
    }

    // -----------------------------------------------------------------------
    // Section 4: Header closing (`section\nend\n`) and 6 cross-unit interactions
    // -----------------------------------------------------------------------

    fn run_section_4(tc_dir: &Path, lean_bin: &Path, report: &mut Report) {
        let _ = writeln!(report, "\n## section_3_header_closing_and_cross_unit");
        let Ok(work) = ProbeDir::new("sec4") else {
            let _ = writeln!(report, "error: failed creating temp dir");
            return;
        };
        let no_lake = work.join("no-lake");
        let env_pairs = clean_lean_env(tc_dir, work.path(), &no_lake);
        let mut lsp = match ManagedLsp::start_direct(lean_bin, None, &env_pairs) {
            Ok(l) => l,
            Err(e) => {
                let _ = writeln!(report, "error: start lean --server failed: {e}");
                return;
            }
        };
        if let Err(e) = lsp.conn.initialize(STEP_TIMEOUT) {
            let _ = writeln!(report, "error: initialize failed: {e}");
            let _ = lsp.shutdown_and_collect();
            return;
        }

        let header_cases = [
            (
                "hdr_empty_valid",
                "section\nend\ntheorem u1 : True := trivial\n",
            ),
            (
                "hdr_init_valid",
                "import Init\nsection\nend\ntheorem u1 : True := trivial\n",
            ),
            (
                "hdr_named_valid",
                "import Init\nsection _krino_hdr\nend _krino_hdr\ntheorem u1 : True := trivial\n",
            ),
            (
                "hdr_named_import_std",
                "import Init\nsection _krino_hdr\nend _krino_hdr\nimport Std\ntheorem u1 : True := trivial\n",
            ),
            (
                "hdr_unnamed_end_indented_def",
                "import Init\nsection\nend\n  def after_indented : Nat := 1\n",
            ),
            (
                "hdr_unnamed_end_indented_ident",
                "import Init\nsection\nend\n  unknown_indented_ident\n",
            ),
            (
                "hdr_named_end_indented_def",
                "import Init\nsection _krino_hdr\nend _krino_hdr\n  def after_indented : Nat := 1\n",
            ),
            (
                "hdr_named_end_indented_ident",
                "import Init\nsection _krino_hdr\nend _krino_hdr\n  unknown_indented_ident\n",
            ),
            (
                "hdr_empty_sec_end_import_std",
                "section\nend\nimport Std\ntheorem u1 : True := trivial\n",
            ),
            (
                "hdr_init_sec_end_import_std",
                "import Init\nsection\nend\nimport Std\ntheorem u1 : True := trivial\n",
            ),
            (
                "hdr_init_sec_end_u1_u2_import_std",
                "import Init\nsection\nend\ntheorem u1 : True := trivial\nsection\nend\nimport Std\ntheorem u2 : True := trivial\n",
            ),
        ];

        for (name, src) in header_cases {
            eval_doc_in_lsp(&mut lsp.conn, work.path(), name, src, report);
        }

        // Six cross-unit interaction cases
        let cross_cases: Vec<(&str, &str, &str, bool)> = vec![
            (
                "case_1_no_trailing_nl",
                "def u1_val : Nat := 1",
                "def u2_val : Nat := 2\n",
                true,
            ),
            (
                "case_2_line_comment_no_nl",
                "def u1_val : Nat := 1 -- trailing comment",
                "def u2_val : Nat := 2\n",
                true,
            ),
            (
                "case_3_unclosed_block_comment",
                "def u1_val : Nat := 1\n/- unclosed block comment\n",
                "def u2_err : Nat := \"err\"\n",
                false,
            ),
            (
                "case_4_unclosed_string",
                "def u1_str : String := \"unclosed\n",
                "def u2_err : Nat := \"err\"\n",
                false,
            ),
            (
                "case_5a_unclosed_section_s",
                "section SecDemo\nvariable (v : Nat)\ndef inside_s : Nat := v\n",
                "def after_s : Nat := v\n",
                false,
            ),
            (
                "case_5b_unclosed_namespace_n",
                "namespace NsDemo\ndef foo : Nat := 1\n",
                "def bar : Nat := foo\n",
                false,
            ),
            (
                "case_5c_open_nat_leak",
                "open Nat\n",
                "def use_open : Nat := succ 0\n",
                false,
            ),
            (
                "case_5d_variable_leak",
                "variable (k : Nat)\n",
                "def use_var : Nat := k\n",
                false,
            ),
            (
                "case_6_hash_exit",
                "def u1_val : Nat := 1\n#exit\n",
                "def u2_err : Nat := \"not_a_nat\"\n",
                false,
            ),
        ];

        for (name, u1, u2, also_raw_concat) in cross_cases {
            let nl_src = format!("{u1}\n{u2}");
            eval_doc_in_lsp(
                &mut lsp.conn,
                work.path(),
                &format!("{name}__sep_nl"),
                &nl_src,
                report,
            );

            let sec_src = format!("{u1}\nsection\nend\n{u2}");
            eval_doc_in_lsp(
                &mut lsp.conn,
                work.path(),
                &format!("{name}__sep_nl_sec_end"),
                &sec_src,
                report,
            );

            if also_raw_concat {
                let raw_sec = format!("{u1}section\nend\n{u2}");
                eval_doc_in_lsp(
                    &mut lsp.conn,
                    work.path(),
                    &format!("{name}__raw_sec_end"),
                    &raw_sec,
                    report,
                );
            }
        }

        let _ = lsp.shutdown_and_collect();
    }

    fn eval_doc_in_lsp(
        conn: &mut LspConn<ChildStdin>,
        dir: &Path,
        name: &str,
        src: &str,
        report: &mut Report,
    ) {
        let path = dir.join(format!("{name}.lean"));
        let _ = fs::write(&path, src);
        let uri = file_uri(&path);
        let _ = conn.did_open(&uri, 1, src);
        let wait_ok = conn.wait_for_diagnostics(&uri, 1, STEP_TIMEOUT).is_ok();
        let diags = conn.diags_for(&uri);
        let prog = conn.progress_for(&uri);
        let _ = writeln!(
            report,
            "doc={name} wait_ok={wait_ok} diag_count={} diags={} progress={}",
            diags.items.len(),
            summarize_lsp_diags(&diags),
            summarize_progress(&prog),
        );
        let _ = conn.did_close(&uri);
    }

    // -----------------------------------------------------------------------
    // Section 5: Incremental elaboration lookback & `section\nend\n` separator
    // -----------------------------------------------------------------------

    fn count_lines(path: &Path) -> usize {
        fs::read_to_string(path)
            .map(|s| s.lines().count())
            .unwrap_or(0)
    }

    fn run_section_5(tc_dir: &Path, lean_bin: &Path, report: &mut Report) {
        let _ = writeln!(report, "\n## section_4_incremental_lookback");
        let Ok(work) = ProbeDir::new("sec5") else {
            let _ = writeln!(report, "error: failed creating temp dir");
            return;
        };
        let no_lake = work.join("no-lake");
        let env_pairs = clean_lean_env(tc_dir, work.path(), &no_lake);

        for (mode_name, sep, u2_line) in [
            ("sep_newline_only_delay0", "\n", 6_i64),
            (
                "sep_named_section_end_delay0",
                "\nsection _krino_sep\nend _krino_sep\n",
                8_i64,
            ),
        ] {
            let counter_file = work.join(format!("counter_{mode_name}.txt"));
            let _ = fs::write(&counter_file, "");
            let counter_escaped = counter_file
                .to_string_lossy()
                .replace('\\', "\\\\")
                .replace('"', "\\\"");
            let doc_src = format!(
                "import Lean\nopen Lean Elab Command in\nrun_cmd do\n  let h <- IO.FS.Handle.mk (System.FilePath.mk \"{counter_escaped}\") IO.FS.Mode.append\n  h.putStrLn \"tick\"\n  h.flush{sep}def unit2_val : Nat := 1\n"
            );
            let doc_path = work.join(format!("lookback_{mode_name}.lean"));
            let _ = fs::write(&doc_path, &doc_src);
            let uri = file_uri(&doc_path);

            let mut lsp = match ManagedLsp::start_direct_with_args(
                lean_bin,
                &["--server", "-Dserver.reportDelayMs=0"],
                None,
                &env_pairs,
            ) {
                Ok(l) => l,
                Err(e) => {
                    let _ = writeln!(report, "{mode_name} start_err={e}");
                    continue;
                }
            };
            if let Err(e) = lsp.conn.initialize(STEP_TIMEOUT) {
                let _ = writeln!(report, "{mode_name} init_err={e}");
                let _ = lsp.shutdown_and_collect();
                continue;
            }

            // v1: initial didOpen
            let _ = lsp.conn.did_open(&uri, 1, &doc_src);
            let wait_v1 = lsp.conn.wait_for_diagnostics(&uri, 1, STEP_TIMEOUT).is_ok();
            let c1 = count_lines(&counter_file);
            let p1 = lsp.conn.progress_for(&uri);
            let d1 = lsp.conn.diags_for(&uri);
            let _ = writeln!(
                report,
                "{mode_name} step=v1_open u2_line={u2_line} wait_ok={wait_v1} counter={c1} earliest_progress={:?} diags={} progress={}",
                earliest_progress_start(&p1),
                summarize_lsp_diags(&d1),
                summarize_progress(&p1),
            );

            // Edit (i): change unit 2 body ("1" -> "2" at cols 23..24)
            let _ = lsp
                .conn
                .did_change_range(&uri, 2, (u2_line, 23), (u2_line, 24), "2");
            let wait_v2 = lsp.conn.wait_for_diagnostics(&uri, 2, STEP_TIMEOUT).is_ok();
            let c2 = count_lines(&counter_file);
            let p2 = lsp.conn.progress_for(&uri);
            let d2 = lsp.conn.diags_for(&uri);
            let _ = writeln!(
                report,
                "{mode_name} step=edit_1_body wait_ok={wait_v2} counter={c2} delta={} earliest_progress={:?} diags={} progress={}",
                c2.saturating_sub(c1),
                earliest_progress_start(&p2),
                summarize_lsp_diags(&d2),
                summarize_progress(&p2),
            );

            // Edit (ii): change unit 2 first token ("def" -> "abbrev" at cols 0..3)
            let _ = lsp
                .conn
                .did_change_range(&uri, 3, (u2_line, 0), (u2_line, 3), "abbrev");
            let wait_v3 = lsp.conn.wait_for_diagnostics(&uri, 3, STEP_TIMEOUT).is_ok();
            let c3 = count_lines(&counter_file);
            let p3 = lsp.conn.progress_for(&uri);
            let d3 = lsp.conn.diags_for(&uri);
            let _ = writeln!(
                report,
                "{mode_name} step=edit_2_first_token wait_ok={wait_v3} counter={c3} delta={} earliest_progress={:?} diags={} progress={}",
                c3.saturating_sub(c2),
                earliest_progress_start(&p3),
                summarize_lsp_diags(&d3),
                summarize_progress(&p3),
            );

            // Edit (iii): change unit 2 leading whitespace (insert "  " at col 0..0)
            let _ = lsp
                .conn
                .did_change_range(&uri, 4, (u2_line, 0), (u2_line, 0), "  ");
            let wait_v4 = lsp.conn.wait_for_diagnostics(&uri, 4, STEP_TIMEOUT).is_ok();
            let c4 = count_lines(&counter_file);
            let p4 = lsp.conn.progress_for(&uri);
            let d4 = lsp.conn.diags_for(&uri);
            let _ = writeln!(
                report,
                "{mode_name} step=edit_3_leading_ws wait_ok={wait_v4} counter={c4} delta={} earliest_progress={:?} diags={} progress={}",
                c4.saturating_sub(c3),
                earliest_progress_start(&p4),
                summarize_lsp_diags(&d4),
                summarize_progress(&p4),
            );

            let _ = lsp.shutdown_and_collect();
        }
    }

    // -----------------------------------------------------------------------
    // Section 6: Real Lean v4.37.1 UTF-16 & lone-CR edge cases
    // -----------------------------------------------------------------------

    fn run_section_6(tc_dir: &Path, lean_bin: &Path, report: &mut Report) {
        let _ = writeln!(report, "\n## section_5_utf16_and_lone_cr");
        let Ok(work) = ProbeDir::new("sec6") else {
            let _ = writeln!(report, "error: failed creating temp dir");
            return;
        };
        let no_lake = work.join("no-lake");
        let env_pairs = clean_lean_env(tc_dir, work.path(), &no_lake);
        let mut lsp = match ManagedLsp::start_direct(lean_bin, None, &env_pairs) {
            Ok(l) => l,
            Err(e) => {
                let _ = writeln!(report, "error: start lean --server failed: {e}");
                return;
            }
        };
        if let Err(e) = lsp.conn.initialize(STEP_TIMEOUT) {
            let _ = writeln!(report, "error: initialize failed: {e}");
            let _ = lsp.shutdown_and_collect();
            return;
        }

        // (a) Non-last-line out-of-bounds columns
        let oob_src = "def a := 1\ntheorem t : True := by\n  trivial\n";
        let oob_path = work.join("oob_nonlast.lean");
        let _ = fs::write(&oob_path, oob_src);
        let oob_uri = file_uri(&oob_path);
        let _ = lsp.conn.did_open(&oob_uri, 1, oob_src);
        let _ = lsp.conn.wait_for_diagnostics(&oob_uri, 1, STEP_TIMEOUT);
        for col in [10_i64, 15, 36] {
            let pg = lsp.conn.plain_goal(&oob_uri, 0, col, STEP_TIMEOUT);
            let _ = writeln!(
                report,
                "case_a_nonlast_plainGoal pos=(0,{col}) resp={}",
                pg.map_or_else(|e| format!("err:{e}"), |v| truncate_text(&v.encode(), 240))
            );
            let edit_path = work.join(format!("oob_nonlast_edit_{col}.lean"));
            let _ = fs::write(&edit_path, oob_src);
            let edit_uri = file_uri(&edit_path);
            let _ = lsp.conn.did_open(&edit_uri, 1, oob_src);
            let _ = lsp.conn.wait_for_diagnostics(&edit_uri, 1, STEP_TIMEOUT);
            let _ = lsp
                .conn
                .did_change_range(&edit_uri, 2, (0, col), (0, col), "@");
            let _ = lsp.conn.wait_for_diagnostics(&edit_uri, 2, STEP_TIMEOUT);
            let diags = lsp.conn.diags_for(&edit_uri);
            let _ = writeln!(
                report,
                "case_a_nonlast_didChange insert='@' at=(0,{col}) diags={}",
                summarize_lsp_diags(&diags)
            );
            let _ = lsp.conn.did_close(&edit_uri);
        }
        let _ = lsp.conn.did_close(&oob_uri);

        // (b) Last-line out-of-bounds columns
        let last_src = "def a := 1\ndef b := 2";
        let last_path = work.join("oob_last.lean");
        let _ = fs::write(&last_path, last_src);
        let last_uri = file_uri(&last_path);
        let _ = lsp.conn.did_open(&last_uri, 1, last_src);
        let _ = lsp.conn.wait_for_diagnostics(&last_uri, 1, STEP_TIMEOUT);
        for col in [10_i64, 50, 200] {
            let pg = lsp.conn.plain_goal(&last_uri, 1, col, STEP_TIMEOUT);
            let hov = lsp.conn.hover(&last_uri, 1, col, STEP_TIMEOUT);
            let _ = writeln!(
                report,
                "case_b_lastline pos=(1,{col}) plainGoal={} hover={}",
                pg.map_or_else(|e| format!("err:{e}"), |v| truncate_text(&v.encode(), 200)),
                hov.map_or_else(|e| format!("err:{e}"), |v| truncate_text(&v.encode(), 200)),
            );
        }
        let last_edit_path = work.join("oob_last_edit.lean");
        let _ = fs::write(&last_edit_path, last_src);
        let last_edit_uri = file_uri(&last_edit_path);
        let _ = lsp.conn.did_open(&last_edit_uri, 1, last_src);
        let _ = lsp
            .conn
            .wait_for_diagnostics(&last_edit_uri, 1, STEP_TIMEOUT);
        let _ = lsp
            .conn
            .did_change_range(&last_edit_uri, 2, (1, 50), (1, 50), "@");
        let _ = lsp
            .conn
            .wait_for_diagnostics(&last_edit_uri, 2, STEP_TIMEOUT);
        let last_diags = lsp.conn.diags_for(&last_edit_uri);
        let _ = writeln!(
            report,
            "case_b_lastline_didChange insert='@' at=(1,50) diags={}",
            summarize_lsp_diags(&last_diags)
        );
        let _ = lsp.conn.did_close(&last_edit_uri);
        let _ = lsp.conn.did_close(&last_uri);

        // (c) Middle of a UTF-16 surrogate pair
        let surr_src = "def \u{1d53d} : Nat := 1\ndef probe_before : Nat := X\u{1d53d}\ndef probe_after : Nat := \u{1d53d}X\n";
        let surr_path = work.join("surrogate_hover.lean");
        let _ = fs::write(&surr_path, surr_src);
        let surr_uri = file_uri(&surr_path);
        let _ = lsp.conn.did_open(&surr_uri, 1, surr_src);
        let _ = lsp.conn.wait_for_diagnostics(&surr_uri, 1, STEP_TIMEOUT);
        for col in [4_i64, 5, 6] {
            let hov = lsp.conn.hover(&surr_uri, 0, col, STEP_TIMEOUT);
            let _ = writeln!(
                report,
                "case_c_surrogate_hover pos=(0,{col}) resp={}",
                hov.map_or_else(|e| format!("err:{e}"), |v| truncate_text(&v.encode(), 240))
            );
            let edit_path = work.join(format!("surrogate_edit_{col}.lean"));
            let _ = fs::write(&edit_path, surr_src);
            let edit_uri = file_uri(&edit_path);
            let _ = lsp.conn.did_open(&edit_uri, 1, surr_src);
            let _ = lsp.conn.wait_for_diagnostics(&edit_uri, 1, STEP_TIMEOUT);
            let _ = lsp
                .conn
                .did_change_range(&edit_uri, 2, (0, col), (0, col), "X");
            let _ = lsp.conn.wait_for_diagnostics(&edit_uri, 2, STEP_TIMEOUT);
            let diags = lsp.conn.diags_for(&edit_uri);
            let _ = writeln!(
                report,
                "case_c_surrogate_didChange insert='X' at=(0,{col}) diags={}",
                summarize_lsp_diags(&diags)
            );
            let _ = lsp.conn.did_close(&edit_uri);
        }
        let _ = lsp.conn.did_close(&surr_uri);

        // (d) Lone CR (\r without \n)
        let cr_src = "def a := 1\rdef b : Nat := \"err\"\n";
        let cr_path = work.join("lone_cr.lean");
        let _ = fs::write(&cr_path, cr_src);
        let cr_uri = file_uri(&cr_path);
        let _ = lsp.conn.did_open(&cr_uri, 1, cr_src);
        let _ = lsp.conn.wait_for_diagnostics(&cr_uri, 1, STEP_TIMEOUT);
        let cr_lsp_diags = lsp.conn.diags_for(&cr_uri);
        let _ = writeln!(
            report,
            "case_d_lone_cr_lsp diags={}",
            summarize_lsp_diags(&cr_lsp_diags)
        );
        let _ = lsp.conn.did_close(&cr_uri);
        let _ = lsp.shutdown_and_collect();

        let mut cmd = Command::new(lean_bin);
        cmd.arg("--json").arg(&cr_path);
        cmd.env_clear();
        cmd.env("PATH", "/usr/bin:/bin")
            .env("TMPDIR", work.path())
            .env("LEAN_SYSROOT", tc_dir)
            .env("LEAN_NUM_THREADS", "2");
        match run_command_timeout(cmd, STEP_TIMEOUT) {
            Ok(out) => {
                let parsed: Vec<Json> = out
                    .stdout
                    .lines()
                    .filter_map(|l| JsonParser::parse(l.trim()).ok())
                    .collect();
                let _ = writeln!(
                    report,
                    "case_d_lone_cr_lean_json exit={:?} diags={}",
                    out.exit_code,
                    summarize_lean_json_diags(&parsed)
                );
            }
            Err(e) => {
                let _ = writeln!(report, "case_d_lone_cr_lean_json err={e}");
            }
        }
    }

    // -----------------------------------------------------------------------
    // Entry point
    // -----------------------------------------------------------------------

    pub fn run() {
        let suite_start = Instant::now();
        let toolchain_dir =
            PathBuf::from(std::env::var_os("KRINO_LEAN_TOOLCHAIN_DIR").expect(
                "KRINO_LEAN_TOOLCHAIN_DIR must be set to an unpacked pinned Lean toolchain",
            ));
        assert!(
            !toolchain_dir.as_os_str().is_empty(),
            "KRINO_LEAN_TOOLCHAIN_DIR must not be empty"
        );
        let lean_bin = toolchain_dir.join("bin").join("lean");
        let lake_bin = toolchain_dir.join("bin").join("lake");
        assert!(
            lean_bin.is_file(),
            "missing bin/lean under '{}'",
            toolchain_dir.display()
        );
        assert!(
            lake_bin.is_file(),
            "missing bin/lake under '{}'",
            toolchain_dir.display()
        );

        let mut report = Report::new();
        let done_signal = Arc::new((Mutex::new(false), Condvar::new()));
        {
            let wd_report = report.clone();
            let wd_done = Arc::clone(&done_signal);
            thread::spawn(move || {
                let (lock, cvar) = &*wd_done;
                let guard = lock.lock().unwrap_or_else(|e| e.into_inner());
                let (guard, _) = cvar
                    .wait_timeout_while(guard, HARD_DEADLINE, |done| !*done)
                    .unwrap_or_else(|e| e.into_inner());
                if !*guard {
                    let partial = wd_report.snapshot();
                    let payload = format!(
                        "\n=== PROBE_REPORT_BEGIN ===\n{partial}\n[WATCHDOG_TIMEOUT: hard {}s deadline reached]\n=== PROBE_REPORT_END ===\n",
                        HARD_DEADLINE.as_secs()
                    );
                    let _ = io::stderr().write_all(payload.as_bytes());
                    let _ = io::stderr().flush();
                    let _ = io::stdout().write_all(payload.as_bytes());
                    let _ = io::stdout().flush();
                    std::process::exit(1);
                }
            });
        }

        let _ = writeln!(report, "toolchain_dir={}", toolchain_dir.display());
        let mut ver_cmd = Command::new(&lean_bin);
        ver_cmd.arg("--version");
        if let Ok(out) = run_command_timeout(ver_cmd, Duration::from_secs(10)) {
            let _ = writeln!(report, "lean_version={}", out.stdout.trim());
        }

        // Priority order: structural probes first (1-5), channel comparison + REPL build last (6).
        if suite_start.elapsed() < SUITE_BUDGET {
            run_section_2(&toolchain_dir, &lean_bin, &mut report);
        } else {
            let _ = writeln!(
                report,
                "\n## section_1_watchdog_setsid_cgroup_kill\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
        if suite_start.elapsed() < SUITE_BUDGET {
            run_section_3(&toolchain_dir, &lean_bin, &lake_bin, &mut report);
        } else {
            let _ = writeln!(
                report,
                "\n## section_2_lake_setup_file_blocking\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
        if suite_start.elapsed() < SUITE_BUDGET {
            run_section_4(&toolchain_dir, &lean_bin, &mut report);
        } else {
            let _ = writeln!(
                report,
                "\n## section_3_header_closing_and_cross_unit\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
        if suite_start.elapsed() < SUITE_BUDGET {
            run_section_5(&toolchain_dir, &lean_bin, &mut report);
        } else {
            let _ = writeln!(
                report,
                "\n## section_4_incremental_lookback\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
        if suite_start.elapsed() < SUITE_BUDGET {
            run_section_6(&toolchain_dir, &lean_bin, &mut report);
        } else {
            let _ = writeln!(
                report,
                "\n## section_5_utf16_and_lone_cr\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
        if suite_start.elapsed() < SUITE_BUDGET {
            run_section_1(
                &toolchain_dir,
                &lean_bin,
                &lake_bin,
                suite_start,
                &mut report,
            );
        } else {
            let _ = writeln!(
                report,
                "\n## section_6_channel_comparison\nskipped: suite budget exhausted (elapsed={}ms)",
                suite_start.elapsed().as_millis()
            );
        }
        let _ = writeln!(
            report,
            "\ntotal_elapsed_ms={}",
            suite_start.elapsed().as_millis()
        );

        {
            let (lock, cvar) = &*done_signal;
            let mut guard = lock.lock().unwrap_or_else(|e| e.into_inner());
            *guard = true;
            cvar.notify_all();
        }
        let final_report = report.snapshot();
        panic!("\n=== PROBE_REPORT_BEGIN ===\n{final_report}\n=== PROBE_REPORT_END ===\n");
    }
}
