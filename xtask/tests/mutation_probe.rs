use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Clone, Copy)]
enum Suite {
    KrinoCheck,
    XtaskBin,
}

struct Mutant {
    id: &'static str,
    suite: Suite,
    file: &'static str,
    old: &'static str,
    new: &'static str,
    why: &'static str,
}

const MUTANTS: &[Mutant] = &[
    // crates/krino-check/src/header.rs & whitelist.rs (m01-m14)
    Mutant {
        id: "m01",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "pub const MAX_HEADER_LINE_BYTES: usize = 4096;",
        new: "pub const MAX_HEADER_LINE_BYTES: usize = 8192;",
        why: "relax 4096-byte first-line cap",
    },
    Mutant {
        id: "m02",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "pub const MAX_HEADER_NESTING_DEPTH: usize = 8;",
        new: "pub const MAX_HEADER_NESTING_DEPTH: usize = 16;",
        why: "relax JSON nesting depth cap",
    },
    Mutant {
        id: "m03",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if body.contains(&b'\\r') {",
        new: "if false && body.contains(&b'\\r') {",
        why: "allow CR/CRLF in first line",
    },
    Mutant {
        id: "m04",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if text.bytes().all(|b| b == b' ' || b == b'\\t') {",
        new: "if text.is_empty() {",
        why: "allow whitespace-only header line",
    },
    Mutant {
        id: "m05",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if parser.pos < parser.bytes.len() {",
        new: "if false && parser.pos < parser.bytes.len() {",
        why: "ignore trailing tokens after JSON object",
    },
    Mutant {
        id: "m06",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if let Some(field) = header.first_mismatch() {",
        new: "if false && let Some(field) = header.first_mismatch() {",
        why: "bypass whitelist field equality check",
    },
    Mutant {
        id: "m07",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "            match entries.entry(key) {\n                Entry::Occupied(occupied) => {\n                    return Err(HeaderError::new(\n                        HeaderErrorKind::DuplicateKey,\n                        format!(\"duplicate JSON object key {:?}\", occupied.key()),\n                    ));\n                }\n                Entry::Vacant(vacant) => {\n                    vacant.insert(value);\n                }\n            }",
        new: "            entries.insert(key, value);",
        why: "allow duplicate JSON object keys (last-wins)",
    },
    Mutant {
        id: "m08",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if !allowed_keys.contains(&key.as_str()) {",
        new: "if false && !allowed_keys.contains(&key.as_str()) {",
        why: "allow unknown JSON keys",
    },
    Mutant {
        id: "m09",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "            Some(b'0') => {\n                self.pos += 1;\n                if self.peek().is_some_and(|b| b.is_ascii_digit()) {",
        new: "            Some(b'0') => {\n                self.pos += 1;\n                if false && self.peek().is_some_and(|b| b.is_ascii_digit()) {",
        why: "allow leading zero in JSON number",
    },
    Mutant {
        id: "m10",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if (0xD800..=0xDBFF).contains(&unit) {",
        new: "if false && (0xD800..=0xDBFF).contains(&unit) {",
        why: "skip high UTF-16 surrogate pair check",
    },
    Mutant {
        id: "m11",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "} else if (0xDC00..=0xDFFF).contains(&unit) {",
        new: "} else if false && (0xDC00..=0xDFFF).contains(&unit) {",
        why: "skip unpaired low UTF-16 surrogate check",
    },
    Mutant {
        id: "m12",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "0x00..=0x1F => {",
        new: "0x00..=0x00 => {",
        why: "allow unescaped 0x01..=0x1F control bytes in JSON string",
    },
    Mutant {
        id: "m13",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if available.len() > remaining {",
        new: "if available.len() > remaining + 1 {",
        why: "off-by-one on bounded first-line read length",
    },
    Mutant {
        id: "m14",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/whitelist.rs",
        old: "        HeaderField::ALL\n            .into_iter()\n            .find(|&field| self.field(field) != field.expected())",
        new: "        HeaderField::ALL[..4]\n            .iter()\n            .copied()\n            .find(|&field| self.field(field) != field.expected())",
        why: "skip LeanGithash in whitelist verification",
    },
    // xtask/src/deps.rs (m15-m24)
    Mutant {
        id: "m15",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "check_duplicate_packages(&manifests, problems);",
        new: "let _ = &manifests;",
        why: "disable duplicate local package name check",
    },
    Mutant {
        id: "m16",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if !resolved_dir.starts_with(&format!(\"{CRATES_WORKSPACE}/\")) {",
        new: "if false && !resolved_dir.starts_with(&format!(\"{CRATES_WORKSPACE}/\")) {",
        why: "allow cross-workspace or outside-crates path target",
    },
    Mutant {
        id: "m17",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if target_name != decl.name {",
        new: "if false && target_name != decl.name {",
        why: "allow path dep pointing to differently named package",
    },
    Mutant {
        id: "m18",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if from_pkg == decl.name {",
        new: "if false && from_pkg == decl.name {",
        why: "allow intra-workspace self-dependency",
    },
    Mutant {
        id: "m19",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "Some(targets) if !targets.contains(decl.name.as_str()) => {",
        new: "Some(targets) if false && !targets.contains(decl.name.as_str()) => {",
        why: "allow disallowed intra-workspace dependency direction",
    },
    Mutant {
        id: "m20",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if version != first_ver {",
        new: "if false && version != first_ver {",
        why: "allow non-uniform package versions inside crates/",
    },
    Mutant {
        id: "m21",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "&& req_ver != target_ver",
        new: "&& false && req_ver != target_ver",
        why: "allow path dep version mismatch with target package version",
    },
    Mutant {
        id: "m22",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if inherits(value) || (!self.in_crates && has_path) {",
        new: "if inherits(value) || has_path {",
        why: "skip exact version check on crates/ path dependencies",
    },
    Mutant {
        id: "m23",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if dep == pkg {",
        new: "if false && dep == pkg {",
        why: "allow self-dependency row in docs/layout.md table",
    },
    Mutant {
        id: "m24",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "                Some(VisitMark::Visiting) => {\n                    if let Some(start) = stack.iter().position(|&item| item == next) {\n                        let mut cycle: Vec<&str> = stack[start..].to_vec();\n                        cycle.push(next);\n                        problems.add(\n                            LAYOUT,\n                            *line_no,\n                            format!(\n                                \"allowed intra-workspace dependencies contain a cycle: {}\",\n                                cycle.join(\" -> \")\n                            ),\n                        );\n                    }\n                }",
        new: "                Some(VisitMark::Visiting) => {\n                    let _ = line_no;\n                }",
        why: "disable cycle detection in docs/layout.md table",
    },
    // xtask/src/pins.rs (m25-m28)
    Mutant {
        id: "m25",
        suite: Suite::XtaskBin,
        file: "xtask/src/pins.rs",
        old: "check_whitelist(tree, &lock, &mut problems);",
        new: "let _ = (tree, &lock);",
        why: "disable whitelist.rs pin check",
    },
    Mutant {
        id: "m26",
        suite: Suite::XtaskBin,
        file: "xtask/src/pins.rs",
        old: "Some(&(line_no, value)) if value != want => {",
        new: "Some(&(line_no, value)) if false && value != want => {",
        why: "ignore mismatched whitelist constant value",
    },
    Mutant {
        id: "m27",
        suite: Suite::XtaskBin,
        file: "xtask/src/pins.rs",
        old: "if found.insert(name, (line_no, value)).is_some() {",
        new: "let _ = found.insert(name, (line_no, value));\n                if false {",
        why: "allow duplicate whitelist constant definition",
    },
    Mutant {
        id: "m28",
        suite: Suite::XtaskBin,
        file: "xtask/src/pins.rs",
        old: "source.version(&lock.exporter_version, problems);",
        new: "let _ = &lock.exporter_version;",
        why: "skip exporter-version format check",
    },
    // xtask/src/corpus.rs (m29-m32)
    Mutant {
        id: "m29",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "if total_passed == 0 {",
        new: "if false && total_passed == 0 {",
        why: "allow zero passed ignored Lean tests",
    },
    Mutant {
        id: "m30",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "if failed > 0 {",
        new: "if false && failed > 0 {",
        why: "allow non-zero failed count in ok summary",
    },
    Mutant {
        id: "m31",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "if passed < declared {",
        new: "if false && passed < declared {",
        why: "allow passed count below declared attribute count",
    },
    Mutant {
        id: "m32",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "if counts.is_empty() {",
        new: "if false && counts.is_empty() {",
        why: "allow zero discovered Lean toolchain test packages",
    },
    // Targeted mutants (m33-m40)
    Mutant {
        id: "m33",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "        if available.is_empty() {\n            return Err(if line.is_empty() {\n                HeaderError::new(HeaderErrorKind::EmptyInput, \"export input is empty\")\n            } else {\n                missing_nl()\n            });\n        }",
        new: "        if available.is_empty() {\n            if line.is_empty() {\n                return Err(HeaderError::new(\n                    HeaderErrorKind::EmptyInput,\n                    \"export input is empty\",\n                ));\n            }\n            line.push(b'\\n');\n            return Ok(line);\n        }",
        why: "accept truncated first line at EOF without trailing newline",
    },
    Mutant {
        id: "m34",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "    let text = std::str::from_utf8(body).map_err(|err| {\n        HeaderError::new(\n            HeaderErrorKind::InvalidUtf8,\n            format!(\"export header is not valid UTF-8: {err}\"),\n        )\n    })?;",
        new: "    let lossy = String::from_utf8_lossy(body);\n    let text: &str = &lossy;",
        why: "replace strict UTF-8 validation with lossy decoding",
    },
    Mutant {
        id: "m35",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "    Ok(ExportHeader {\n        exporter_name,\n        exporter_version,\n        format_version,\n        lean_version,\n        lean_githash,\n    })",
        new: "    let _ = exporter_version;\n    Ok(ExportHeader {\n        exporter_name,\n        exporter_version: format_version.clone(),\n        format_version,\n        lean_version,\n        lean_githash,\n    })",
        why: "substitute format.version for exporter.version in extract_header",
    },
    Mutant {
        id: "m36",
        suite: Suite::XtaskBin,
        file: "xtask/src/pins.rs",
        old: "        (\"EXPORTER_VERSION\", lock.exporter_version.get_ref().as_str()),\n        (\"FORMAT_VERSION\", lock.export_format.get_ref().as_str()),",
        new: "        (\"EXPORTER_VERSION\", lock.export_format.get_ref().as_str()),\n        (\"FORMAT_VERSION\", lock.exporter_version.get_ref().as_str()),",
        why: "swap exporter_version and export_format in pins whitelist table",
    },
    Mutant {
        id: "m37",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "                match allowed_map.get(from_pkg) {\n                    None => {\n                        problems.add(\n                            manifest.path,\n                            decl.line,\n                            format!(\n                                \"{}: package {from_pkg} is not listed in {LAYOUT} allowed intra-workspace dependencies\",\n                                decl.name\n                            ),\n                        );\n                    }",
        new: "                match allowed_map.get(from_pkg) {\n                    None => {}",
        why: "allow unlisted crates/ package to declare intra-workspace path dep",
    },
    Mutant {
        id: "m38",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "            let target_ok = if decl.inherited {\n                let Some(offered) = root_offered.iter().find(|o| o.name == decl.name) else {\n                    continue;\n                };\n                if !offered.has_path {\n                    continue;\n                }\n                valid_offered_paths.contains(offered.name.as_str())",
        new: "            let target_ok = if decl.inherited {\n                continue;",
        why: "skip direction checks for workspace-inherited path dependencies",
    },
    Mutant {
        id: "m39",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "const DEPENDENCY_TABLES: [&str; 5] = [\n    \"dependencies\",\n    \"dev-dependencies\",\n    \"dev_dependencies\",\n    \"build-dependencies\",\n    \"build_dependencies\",\n];",
        new: "const DEPENDENCY_TABLES: [&str; 1] = [\"dependencies\"];",
        why: "only inspect [dependencies], omitting dev and build tables",
    },
    Mutant {
        id: "m40",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "if status != \"ok\" {",
        new: "if false && status != \"ok\" {",
        why: "ignore non-ok status in cargo test summary line",
    },
    // Second-batch mutants (m41-m57; m56 fixed to EXPORTER_VERSION="3.1.1" so only whitelist_pins catches it)
    Mutant {
        id: "m41",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if self.peek() == Some(expected) {",
        new: "if self.peek().is_some() { let _ = expected;",
        why: "accept any byte in expect_byte instead of expected delimiter",
    },
    Mutant {
        id: "m42",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "self.expect_byte(b':')?;",
        new: "let _ = self.expect_byte(b':');",
        why: "allow missing colon between JSON object key and value",
    },
    Mutant {
        id: "m43",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                _ => return Err(self.malformed(\"expected ',' or '}' in JSON object\")),",
        new: "                Some(b'\"') => {}\n                _ => return Err(self.malformed(\"expected ',' or '}' in JSON object\")),",
        why: "allow omitting comma between JSON object members",
    },
    Mutant {
        id: "m44",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "Ok(_) => return Err(too_long()),",
        new: "Ok(_) => return Err(missing_nl()),",
        why: "misclassify 4097th byte after 4096-byte boundary as MissingNewline",
    },
    Mutant {
        id: "m45",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "        let available = match reader.fill_buf() {\n            Ok(buf) => buf,\n            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,\n            Err(err) => return Err(io_err(err)),\n        };",
        new: "        let available = match reader.fill_buf() {\n            Ok(buf) => buf,\n            Err(err) => return Err(io_err(err)),\n        };",
        why: "stop retrying Interrupted in first-line read loop",
    },
    Mutant {
        id: "m46",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "pub const MAX_HEADER_NESTING_DEPTH: usize = 8;",
        new: "pub const MAX_HEADER_NESTING_DEPTH: usize = 7;",
        why: "over-tighten JSON nesting depth cap below 8",
    },
    Mutant {
        id: "m47",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                Some(b']') => {\n                    self.pos += 1;\n                    self.depth -= 1;\n                    return Ok(JsonValue::Array);\n                }",
        new: "                Some(b']') => {\n                    self.pos += 1;\n                    return Ok(JsonValue::Array);\n                }",
        why: "omit depth decrement on non-empty array close",
    },
    Mutant {
        id: "m48",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                Some(b'}') => {\n                    self.pos += 1;\n                    self.depth -= 1;\n                    return Ok(JsonValue::Object(entries));\n                }",
        new: "                Some(b'}') => {\n                    self.pos += 1;\n                    return Ok(JsonValue::Object(entries));\n                }",
        why: "omit depth decrement on non-empty object close",
    },
    Mutant {
        id: "m49",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "((u32::from(unit) - 0xD800) << 10)",
        new: "((u32::from(unit) - 0xD800) << 9)",
        why: "corrupt UTF-16 surrogate pair bit shift",
    },
    Mutant {
        id: "m50",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "            b'n' => Ok('\\n'),\n            b'r' => Ok('\\r'),",
        new: "            b'n' => Ok('\\r'),\n            b'r' => Ok('\\n'),",
        why: "swap \\n and \\r JSON string escape decoding",
    },
    Mutant {
        id: "m51",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "if trimmed != LEAN_TOOLCHAIN_IGNORE_ATTR {",
        new: "if false && trimmed != LEAN_TOOLCHAIN_IGNORE_ATTR {",
        why: "allow unrecognized or bare #[ignore] attributes in crates/",
    },
    Mutant {
        id: "m52",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "        else {\n            return Err(format!(\n                \"{path}: declares `{LEAN_TOOLCHAIN_IGNORE_ATTR}` but matches no package manifest in crates/\"\n            ));\n        };",
        new: "        else {\n            continue;\n        };",
        why: "silently ignore orphan .rs file declaring Lean toolchain test",
    },
    Mutant {
        id: "m53",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "        let (had_comment, outside) = strip_html_comments(line, &mut in_html_comment);",
        new: "        let _ = (was_in_comment, &mut in_html_comment);\n        let (had_comment, outside) = (false, line.to_string());",
        why: "disable HTML comment detection in allowed deps section parser",
    },
    Mutant {
        id: "m54",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if lead.len() > 3 || lead.bytes().any(|b| b != b' ') {",
        new: "if false && (lead.len() > 3 || lead.bytes().any(|b| b != b' ')) {",
        why: "accept 4-space or non-space indented table rows in docs/layout.md",
    },
    Mutant {
        id: "m55",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "        if md_line.code {\n            if in_section && table_started {\n                table_finished = true;\n            }\n            continue;\n        }",
        new: "        if md_line.code {\n            continue;\n        }",
        why: "allow extra table rows after a fenced code block in docs/layout.md",
    },
    Mutant {
        id: "m56",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/whitelist.rs",
        old: "pub const EXPORTER_VERSION: &str = \"3.1.0\";",
        new: "pub const EXPORTER_VERSION: &str = \"3.1.1\";",
        why: "diverge compiled EXPORTER_VERSION from toolchain/lean.toml (non-colliding value)",
    },
    Mutant {
        id: "m57",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                    Ok([]) => return Err(missing_nl()),\n                    Ok(_) => return Err(too_long()),\n                    Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,\n                    Err(err) => return Err(io_err(err)),",
        new: "                    Ok([]) => return Err(missing_nl()),\n                    Ok(_) => return Err(too_long()),\n                    Err(err) => return Err(io_err(err)),",
        why: "stop retrying Interrupted in 4096-byte probe loop",
    },
    // Third-batch mutants: all 12 additional accept-malformed header mutants + ignore/indent/swap hardening (m58-m74)
    Mutant {
        id: "m58",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                Some(b'}') => {\n                    self.pos += 1;\n                    self.depth -= 1;\n                    return Ok(JsonValue::Object(entries));\n                }",
        new: "                Some(b'}') | None => {\n                    self.pos += 1;\n                    self.depth -= 1;\n                    return Ok(JsonValue::Object(entries));\n                }",
        why: "treat EOF as closing brace in JSON object",
    },
    Mutant {
        id: "m59",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                Some(b',') => {\n                    self.pos += 1;\n                    self.skip_ws();\n                }\n                Some(b'}') => {",
        new: "                Some(b',') => {\n                    while self.peek() == Some(b',') {\n                        self.pos += 1;\n                        self.skip_ws();\n                    }\n                }\n                Some(b'}') => {",
        why: "allow consecutive commas between JSON object members",
    },
    Mutant {
        id: "m60",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                Some(b',') => {\n                    self.pos += 1;\n                    self.skip_ws();\n                }\n                Some(b'}') => {",
        new: "                Some(b',' | b';') => {\n                    self.pos += 1;\n                    self.skip_ws();\n                }\n                Some(b'}') => {",
        why: "accept semicolon as JSON object member separator",
    },
    Mutant {
        id: "m61",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "        if self.peek() == Some(b'}') {\n            self.pos += 1;\n            self.depth -= 1;\n            return Ok(JsonValue::Object(entries));\n        }\n        loop {",
        new: "        if self.peek() == Some(b'}') {\n            self.pos += 1;\n            self.depth -= 1;\n            return Ok(JsonValue::Object(entries));\n        }\n        if self.peek() == Some(b',') {\n            self.pos += 1;\n            self.skip_ws();\n        }\n        loop {",
        why: "allow leading comma immediately after opening object brace",
    },
    Mutant {
        id: "m62",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "while matches!(self.peek(), Some(b' ' | b'\\t')) {",
        new: "while matches!(self.peek(), Some(b' ' | b'\\t' | 0x0B)) {",
        why: "treat vertical tab 0x0B as JSON whitespace",
    },
    Mutant {
        id: "m63",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if parser.pos < parser.bytes.len() {",
        new: "if parser.pos < parser.bytes.len() && parser.peek() != Some(b'}') {",
        why: "tolerate extra trailing closing brace after JSON object",
    },
    Mutant {
        id: "m64",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/whitelist.rs",
        old: ".find(|&field| self.field(field) != field.expected())",
        new: ".find(|&field| !self.field(field).starts_with(field.expected()))",
        why: "use prefix matching instead of exact equality for whitelist fields",
    },
    Mutant {
        id: "m65",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "let mut exporter_obj = expect_object(exporter_val, \"meta.exporter\", &[\"name\", \"version\"])?;",
        new: "let mut exporter_obj = expect_object(exporter_val, \"meta.exporter\", &[\"name\", \"version\", \"extra\"])?;",
        why: "allow unknown key inside meta.exporter",
    },
    Mutant {
        id: "m66",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "let mut lean_obj = expect_object(lean_val, \"meta.lean\", &[\"version\", \"githash\"])?;",
        new: "let mut lean_obj = expect_object(lean_val, \"meta.lean\", &[\"version\", \"githash\", \"extra\"])?;",
        why: "allow unknown key inside meta.lean",
    },
    Mutant {
        id: "m67",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "                Entry::Occupied(occupied) => {\n                    return Err(HeaderError::new(\n                        HeaderErrorKind::DuplicateKey,\n                        format!(\"duplicate JSON object key {:?}\", occupied.key()),\n                    ));\n                }",
        new: "                Entry::Occupied(mut occupied) => {\n                    if self.depth >= 3 {\n                        return Err(HeaderError::new(\n                            HeaderErrorKind::DuplicateKey,\n                            format!(\"duplicate JSON object key {:?}\", occupied.key()),\n                        ));\n                    }\n                    occupied.insert(value);\n                }",
        why: "skip duplicate-key check at root and meta depths (depth < 3)",
    },
    Mutant {
        id: "m68",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "b'a'..=b'f' => u16::from(byte - b'a' + 10),",
        new: "b'a'..=b'g' => u16::from(byte - b'a' + 10),",
        why: "accept lowercase 'g' as hex digit in \\uXXXX escape",
    },
    Mutant {
        id: "m69",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "while matches!(self.peek(), Some(b' ' | b'\\t')) {",
        new: "while matches!(self.peek(), Some(b' ' | b'\\t' | 0x0C)) {",
        why: "treat form feed 0x0C as JSON whitespace",
    },
    Mutant {
        id: "m70",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/header.rs",
        old: "if parser.pos < parser.bytes.len() {",
        new: "if parser.pos < parser.bytes.len() && parser.peek() != Some(b',') {",
        why: "tolerate extra trailing comma after JSON object",
    },
    Mutant {
        id: "m71",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "            if !((trimmed.contains(\"#[\") && has_ignore_ident(trimmed))\n                || trimmed.contains(\"ignore = \\\"\")\n                || trimmed.trim_end_matches(',') == \"ignore\")",
        new: "            let _ = has_ignore_ident(trimmed);\n            if !(trimmed.contains(\"#[ignore\")\n                || trimmed.contains(\"#[ ignore\")\n                || trimmed.contains(\"ignore = \\\"\")\n                || trimmed.trim_end_matches(',') == \"ignore\")",
        why: "stop catching bare #[cfg_attr(..., ignore)] attributes in crates/",
    },
    Mutant {
        id: "m72",
        suite: Suite::XtaskBin,
        file: "xtask/src/corpus.rs",
        old: "                || trimmed.trim_end_matches(',') == \"ignore\")",
        new: "                || false)",
        why: "stop catching multiline standalone ignore/ignore, lines in crates/",
    },
    Mutant {
        id: "m73",
        suite: Suite::XtaskBin,
        file: "xtask/src/deps.rs",
        old: "if lead.len() > 3 || lead.bytes().any(|b| b != b' ') {",
        new: "if lead.len() > 3 || outside.starts_with('\\t') {",
        why: "accept space-plus-tab or non-ASCII leading whitespace before table rows",
    },
    Mutant {
        id: "m74",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/tests/whitelist_pins.rs",
        old: "    (HeaderField::ExporterVersion, \"exporter-version\"),\n    (HeaderField::FormatVersion, \"export-format\"),",
        new: "    (HeaderField::ExporterVersion, \"export-format\"),\n    (HeaderField::FormatVersion, \"exporter-version\"),",
        why: "swap exporter-version and export-format mapping in whitelist_pins.rs",
    },
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask lives inside repo root")
        .to_path_buf()
}

#[derive(Clone, Copy)]
enum Verdict {
    Killed,
    Survived,
    NotBuilt,
    Error,
}

impl Verdict {
    fn as_str(self) -> &'static str {
        match self {
            Verdict::Killed => "KILLED",
            Verdict::Survived => "SURVIVED",
            Verdict::NotBuilt => "NOT_BUILT",
            Verdict::Error => "ERROR",
        }
    }
}

fn run_suite(work: &Path, target_dir: &Path, suite: Suite) -> (Verdict, String) {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut cmd = Command::new(cargo);
    cmd.current_dir(work)
        .env("CARGO_TARGET_DIR", target_dir)
        .env("CARGO_TERM_COLOR", "never");
    match suite {
        Suite::KrinoCheck => {
            cmd.args([
                "test",
                "--no-fail-fast",
                "--offline",
                "--locked",
                "--manifest-path",
                "crates/Cargo.toml",
                "-p",
                "krino-check",
            ]);
        }
        Suite::XtaskBin => {
            cmd.args([
                "test",
                "--no-fail-fast",
                "--offline",
                "--locked",
                "--manifest-path",
                "xtask/Cargo.toml",
                "--bin",
                "xtask",
            ]);
        }
    }
    let output = cmd.output().expect("spawn cargo test");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let not_built = stderr.contains("could not compile") || stdout.contains("could not compile");
    if not_built {
        let detail = stderr
            .lines()
            .find(|line| line.starts_with("error"))
            .unwrap_or("compile error")
            .to_string();
        return (Verdict::NotBuilt, detail);
    }
    if output.status.success() {
        return (Verdict::Survived, String::new());
    }
    let failed_tests: Vec<&str> = stdout
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("test ")?;
            let name = rest.strip_suffix(" ... FAILED")?;
            Some(name)
        })
        .collect();
    if !failed_tests.is_empty() {
        return (Verdict::Killed, failed_tests.join(","));
    }
    let combined = format!(
        "status={} stderr={:?} stdout_tail={:?}",
        output.status,
        stderr
            .chars()
            .rev()
            .take(200)
            .collect::<String>()
            .chars()
            .rev()
            .collect::<String>(),
        stdout
            .chars()
            .rev()
            .take(200)
            .collect::<String>()
            .chars()
            .rev()
            .collect::<String>()
    );
    (Verdict::Error, combined)
}

#[test]
fn run_header_whitelist_single_point_mutations() {
    let root = repo_root();
    let work = std::env::temp_dir().join(format!("krino-mut-probe-{}", std::process::id()));
    let _ = fs::remove_dir_all(&work);
    let clone = Command::new("git")
        .args(["clone", "--quiet", "--shared"])
        .arg(&root)
        .arg(&work)
        .status()
        .expect("git clone");
    assert!(clone.success(), "git clone failed");
    let target_dir = work.join("mut-target");

    let (base_check, check_detail) = run_suite(&work, &target_dir, Suite::KrinoCheck);
    assert!(
        matches!(base_check, Verdict::Survived),
        "baseline krino-check tests failed: {} ({check_detail})",
        base_check.as_str()
    );
    let (base_xtask, xtask_detail) = run_suite(&work, &target_dir, Suite::XtaskBin);
    assert!(
        matches!(base_xtask, Verdict::Survived),
        "baseline xtask tests failed: {} ({xtask_detail})",
        base_xtask.as_str()
    );

    let mut killed = 0usize;
    let mut survived = 0usize;
    let mut not_built = 0usize;
    let mut errored = 0usize;
    let mut lines = Vec::new();
    let started_all = Instant::now();

    for mutant in MUTANTS {
        let path = work.join(mutant.file);
        let original = fs::read_to_string(&path)
            .unwrap_or_else(|err| panic!("{}: read {}: {err}", mutant.id, mutant.file));
        let occurrences = original.matches(mutant.old).count();
        assert_eq!(
            occurrences, 1,
            "{}: expected 1 occurrence in {}, found {occurrences}",
            mutant.id, mutant.file
        );
        let mutated = original.replacen(mutant.old, mutant.new, 1);
        fs::write(&path, &mutated).expect("write mutated file");
        let started = Instant::now();
        let (verdict, detail) = run_suite(&work, &target_dir, mutant.suite);
        fs::write(&path, &original).expect("restore original file");
        let elapsed = started.elapsed().as_secs_f32();
        match verdict {
            Verdict::Killed => killed += 1,
            Verdict::Survived => survived += 1,
            Verdict::NotBuilt => not_built += 1,
            Verdict::Error => errored += 1,
        }
        lines.push(format!(
            "{}\t{}\t{:.1}s\t{}\t{}\t{}",
            mutant.id,
            verdict.as_str(),
            elapsed,
            mutant.file,
            mutant.why,
            detail
        ));
    }

    let _ = fs::remove_dir_all(&work);
    let summary = format!(
        "TOTAL={} KILLED={} SURVIVED={} NOT_BUILT={} ERROR={} ELAPSED={:.1}s",
        MUTANTS.len(),
        killed,
        survived,
        not_built,
        errored,
        started_all.elapsed().as_secs_f32()
    );
    panic!(
        "\nMUTATION_PROBE_REPORT_START\n{summary}\n{}\nMUTATION_PROBE_REPORT_END\n",
        lines.join("\n")
    );
}
