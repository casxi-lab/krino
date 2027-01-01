use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Clone, Copy)]
enum Suite {
    Xtask,
    KrinoCheck,
    KrinoExport,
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
    // xtask/src/corpus.rs (m01-m06, m71-m72)
    Mutant {
        id: "m01",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "            if b == b'\\\\' {\n                i += 2;\n                continue;\n            }",
        new: "            if false && b == b'\\\\' {\n                i += 2;\n                continue;\n            }",
        why: "skip backslash escape handling in strip_line_comment",
    },
    Mutant {
        id: "m02",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "        } else if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {",
        new: "        } else if false && b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {",
        why: "stop stripping trailing // comments before ignore check",
    },
    Mutant {
        id: "m03",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "            if trimmed != LEAN_TOOLCHAIN_IGNORE_ATTR {",
        new: "            if false && trimmed != LEAN_TOOLCHAIN_IGNORE_ATTR {",
        why: "accept unrecognized ignore attributes as pinned Lean tests",
    },
    Mutant {
        id: "m04",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "                    && has_ignore_ident(code))",
        new: "                    && false)",
        why: "skip attribute ignore-ident match in code_attr_ignore",
    },
    Mutant {
        id: "m05",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "                || code.contains(\"ignore = \\\"\")",
        new: "                || false",
        why: "skip standalone ignore = \"...\" line match",
    },
    Mutant {
        id: "m06",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "                || code.trim_end_matches(',') == \"ignore\";",
        new: "                || false;",
        why: "skip standalone ignore token line match",
    },
    // crates/krino-check/src/rewrite.rs (m07-m20)
    Mutant {
        id: "m07",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "    if let Some(pos) = bytes.iter().position(|&b| b == b'\\r') {",
        new: "    if let Some(pos) = bytes.iter().position(|&b| false && b == b'\\r') {",
        why: "allow carriage-return byte (0x0D) in source",
    },
    Mutant {
        id: "m08",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "    if spans.is_empty() {\n        return Err(RewriteError::new(R::EmptySpans, \"no rewrite spans\"));\n    }",
        new: "    if false && spans.is_empty() {\n        return Err(RewriteError::new(R::EmptySpans, \"no rewrite spans\"));\n    }",
        why: "accept empty rewrite span list",
    },
    Mutant {
        id: "m09",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if span.start >= span.end {",
        new: "        if span.start > span.end {",
        why: "accept zero-length rewrite span",
    },
    Mutant {
        id: "m10",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if end > len {",
        new: "        if end > len.saturating_add(100) {",
        why: "skip upper-bound check on span.end",
    },
    Mutant {
        id: "m11",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if let Some(pe) = prev_end\n            && start < pe\n        {",
        new: "        if let Some(pe) = prev_end\n            && false\n            && start < pe\n        {",
        why: "allow unsorted or overlapping spans",
    },
    Mutant {
        id: "m12",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if let Some(pe) = prev_end\n            && start < pe\n        {",
        new: "        if let Some(pe) = prev_end\n            && start <= pe\n        {",
        why: "reject adjacent non-overlapping spans",
    },
    Mutant {
        id: "m13",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if !source_text.is_char_boundary(start) || !source_text.is_char_boundary(end) {",
        new: "        if !source_text.is_char_boundary(end) {",
        why: "skip UTF-8 char-boundary check on span.start",
    },
    Mutant {
        id: "m14",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if !source_text.is_char_boundary(start) || !source_text.is_char_boundary(end) {",
        new: "        if !source_text.is_char_boundary(start) {",
        why: "skip UTF-8 char-boundary check on span.end",
    },
    Mutant {
        id: "m15",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "pub const PROOF_REPLACEMENT: &[u8] = b\":= sorry\";",
        new: "pub const PROOF_REPLACEMENT: &[u8] = b\":= sorry \";",
        why: "alter fixed replacement bytes",
    },
    Mutant {
        id: "m16",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "    let _ = validate_lf_utf8(rewritten, \"rewritten\")?;",
        new: "    let _ = std::str::from_utf8(rewritten).map_err(|e| RewriteError::new(R::InvalidUtf8, e.to_string()))?;",
        why: "skip CR check on rewritten buffer in verify_rewritten_source",
    },
    Mutant {
        id: "m17",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if rew_gap != gap {",
        new: "        if false && rew_gap != gap {",
        why: "ignore byte difference outside spans before span",
    },
    Mutant {
        id: "m18",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "        if rep != PROOF_REPLACEMENT {",
        new: "        if false && rep != PROOF_REPLACEMENT {",
        why: "ignore non-matching replacement inside span",
    },
    Mutant {
        id: "m19",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "    if rewritten.get(rew_pos..) != Some(tail) {",
        new: "    if false && rewritten.get(rew_pos..) != Some(tail) {",
        why: "ignore byte difference after final span",
    },
    Mutant {
        id: "m20",
        suite: Suite::KrinoCheck,
        file: "crates/krino-check/src/rewrite.rs",
        old: "    out.extend_from_slice(&source[cursor..]);",
        new: "    let _ = cursor;",
        why: "omit trailing source bytes during rewrite",
    },
    // crates/krino-export/src/lib.rs (m21-m42, m73)
    Mutant {
        id: "m21",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if !root_meta.is_dir() || root_meta.file_type().is_symlink() {",
        new: "        if false && (!root_meta.is_dir() || root_meta.file_type().is_symlink()) {",
        why: "skip toolchain root directory/symlink check",
    },
    Mutant {
        id: "m22",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if name.starts_with('-') {\n        return Err(ExportRunError::InvalidRequest(format!(\n            \"module_name {name:?} must not start with '-'\"",
        new: "    if false && name.starts_with('-') {\n        return Err(ExportRunError::InvalidRequest(format!(\n            \"module_name {name:?} must not start with '-'\"",
        why: "skip leading-dash rejection on module_name",
    },
    Mutant {
        id: "m23",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if !valid_first || !valid_rest {",
        new: "    if false && (!valid_first || !valid_rest) {",
        why: "allow invalid identifier characters in module_name",
    },
    Mutant {
        id: "m24",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if targets.is_empty() {\n        return Err(ExportRunError::InvalidRequest(\n            \"targets must not be empty\".to_owned(),\n        ));\n    }",
        new: "    if false && targets.is_empty() {\n        return Err(ExportRunError::InvalidRequest(\n            \"targets must not be empty\".to_owned(),\n        ));\n    }",
        why: "allow empty export targets list",
    },
    Mutant {
        id: "m25",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if t.starts_with('-') {\n            return Err(ExportRunError::InvalidRequest(format!(\n                \"target {t:?} must not start with '-'\"",
        new: "        if false && t.starts_with('-') {\n            return Err(ExportRunError::InvalidRequest(format!(\n                \"target {t:?} must not start with '-'\"",
        why: "allow flag-like target name starting with '-'",
    },
    Mutant {
        id: "m26",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if t.bytes().any(|b| b.is_ascii_whitespace()) || !is_valid_target_name(t) {",
        new: "        if false && (t.bytes().any(|b| b.is_ascii_whitespace()) || !is_valid_target_name(t)) {",
        why: "allow whitespace or invalid target name",
    },
    Mutant {
        id: "m27",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if !seen.insert(t) {",
        new: "        if false && !seen.insert(t) {",
        why: "allow duplicate target constant names",
    },
    Mutant {
        id: "m28",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        .map(|bytes| (bytes / (1024 * 1024)).max(1))",
        new: "        .map(|bytes| bytes / (1024 * 1024))",
        why: "drop minimum 1 MiB clamp in budget_memory_mb",
    },
    Mutant {
        id: "m29",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if let Some(hb) = budget.max_heartbeats {\n        args.push(format!(\"-DmaxHeartbeats={hb}\"));\n    }\n    args.push(\"-o\".to_owned());",
        new: "    let _ = budget.max_heartbeats;\n    args.push(\"-o\".to_owned());",
        why: "omit -DmaxHeartbeats from lean compile args",
    },
    Mutant {
        id: "m30",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        budget\n            .max_heartbeats\n            .map_or_else(|| \"default\".to_owned(), |hb| hb.to_string()),",
        new: "        \"default\".to_owned(),",
        why: "ignore max_heartbeats in build_lean_extract_args",
    },
    Mutant {
        id: "m31",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    args.push(module_name.to_owned());\n    args.push(\"--\".to_owned());\n    args.extend(targets.iter().map(|t| (*t).to_owned()));\n    args",
        new: "    args.push(module_name.to_owned());\n    args.extend(targets.iter().map(|t| (*t).to_owned()));\n    args",
        why: "omit -- separator in build_leanexport_args",
    },
    Mutant {
        id: "m32",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if raw.len() > MAX_SPAN_REPORT_BYTES {",
        new: "    if false && raw.len() > MAX_SPAN_REPORT_BYTES {",
        why: "skip MAX_SPAN_REPORT_BYTES cap in span parser",
    },
    Mutant {
        id: "m33",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if raw.contains(&b'\\r') {",
        new: "    if false && raw.contains(&b'\\r') {",
        why: "allow CR bytes in span JSON report",
    },
    Mutant {
        id: "m34",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if root.len() != 1 {",
        new: "    if false && root.len() != 1 {",
        why: "allow extra root keys in span JSON report",
    },
    Mutant {
        id: "m35",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if obj.len() != 3 {",
        new: "        if false && obj.len() != 3 {",
        why: "allow extra keys inside theorem span entry",
    },
    Mutant {
        id: "m36",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if !expected.contains(name.as_str()) {",
        new: "        if false && !expected.contains(name.as_str()) {",
        why: "allow unexpected theorem not in targets",
    },
    Mutant {
        id: "m37",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if !seen.insert(name.clone()) {",
        new: "        if false && !seen.insert(name.clone()) {",
        why: "allow duplicate theorem in span report",
    },
    Mutant {
        id: "m38",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if seen.len() != expected.len() {",
        new: "    if false && seen.len() != expected.len() {",
        why: "allow missing requested target in span report",
    },
    Mutant {
        id: "m39",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if text.len() <= MAX_ELAB_DIAGNOSTICS_BYTES {",
        new: "    if true || text.len() <= MAX_ELAB_DIAGNOSTICS_BYTES {",
        why: "disable diagnostic truncation in bound_diagnostics",
    },
    Mutant {
        id: "m40",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if is_forbidden_olean_path(path) {",
        new: "    if false && is_forbidden_olean_path(path) {",
        why: "skip .olean path check in read_handoff_file_checked",
    },
    Mutant {
        id: "m41",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        if data.len() >= OLEAN_MAGIC.len() && data.starts_with(OLEAN_MAGIC) {",
        new: "        if false && data.len() >= OLEAN_MAGIC.len() && data.starts_with(OLEAN_MAGIC) {",
        why: "skip .olean magic check in read_handoff_file_checked",
    },
    Mutant {
        id: "m42",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "    if actual != expected {\n        return Err(ExportRunError::ToolchainDigestMismatch {",
        new: "    if false && actual != expected {\n        return Err(ExportRunError::ToolchainDigestMismatch {",
        why: "ignore binary SHA-256 mismatch in verify_binary_digest",
    },
    // crates/krino-export/src/runner.rs (m43-m49, m51-m55, m74-m75)
    Mutant {
        id: "m43",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    let unconsumed = dispatch.take().is_some();",
        new: "    let unconsumed = false;",
        why: "skip clearing and checking single-slot ExportDispatch after submit_single",
    },
    Mutant {
        id: "m44",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "        if cancel.load(Ordering::Acquire) && !cancel_sent {",
        new: "        if false && cancel.load(Ordering::Acquire) && !cancel_sent {",
        why: "ignore cancellation flag in run_worker_job loop",
    },
    Mutant {
        id: "m45",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "        let clean_note = cleanup_err(&mut handoff_dir);\n        let diag = append_note(",
        new: "        let clean_note: Option<String> = None;\n        std::mem::forget(handoff_dir);\n        let diag = append_note(",
        why: "skip handoff_dir cleanup on non-success exit",
    },
    Mutant {
        id: "m46",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::ElaborationError,\n            )) => Err(ExportRunError::ElaborationFailed {",
        new: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(99),\n            )) => Err(ExportRunError::ElaborationFailed {",
        why: "misclassify SemanticError::ElaborationError",
    },
    Mutant {
        id: "m47",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(WORKER_EXIT_EXPORT_OVERSIZED),\n            )) => Err(ExportRunError::ExportOversized {",
        new: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(98),\n            )) => Err(ExportRunError::ExportOversized {",
        why: "misclassify WORKER_EXIT_EXPORT_OVERSIZED",
    },
    Mutant {
        id: "m48",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(WORKER_EXIT_EXPORT_TRUNCATED),\n            )) => Err(ExportRunError::ExportTruncated { side, detail: diag }),",
        new: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(97),\n            )) => Err(ExportRunError::ExportTruncated { side, detail: diag }),",
        why: "misclassify WORKER_EXIT_EXPORT_TRUNCATED",
    },
    Mutant {
        id: "m49",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(WORKER_EXIT_SPAN_EXTRACTOR_ERROR),\n            )) => Err(ExportRunError::SpanExtractionFailed(diag)),",
        new: "            TerminalState::Completed(CompletedOutcome::SemanticError(\n                SemanticError::NonZeroExit(96),\n            )) => Err(ExportRunError::SpanExtractionFailed(diag)),",
        why: "misclassify WORKER_EXIT_SPAN_EXTRACTOR_ERROR",
    },
    // m50 replaces equivalent final_kind check with LEAN_PATH isolation check in worker
    Mutant {
        id: "m50",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        .env(\"LEAN_PATH\", scratch)",
        new: "        .env(\"LEAN_PATH\", \"/poisoned/extra\")",
        why: "corrupt LEAN_PATH instead of setting it strictly to job scratch dir",
    },
    Mutant {
        id: "m51",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    if request.source.contains(&b'\\r') {",
        new: "    if false && request.source.contains(&b'\\r') {",
        why: "skip CR source check in export_and_seal",
    },
    Mutant {
        id: "m52",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    toolchain.verify_digests()?;",
        new: "    let _ = toolchain;",
        why: "skip toolchain digest verification before launch",
    },
    Mutant {
        id: "m53",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    if request.statement_mode == StatementSideMode::RewriteToSorry {",
        new: "    if false && request.statement_mode == StatementSideMode::RewriteToSorry {",
        why: "skip statement-side phase in RewriteToSorry mode",
    },
    Mutant {
        id: "m54",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    if let Some(hb) = options.budget.max_heartbeats {\n        args.extend([\"--max-heartbeats\".to_owned(), hb.to_string()]);\n    }",
        new: "    let _ = options.budget.max_heartbeats;",
        why: "omit --max-heartbeats in worker argv",
    },
    Mutant {
        id: "m55",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "        if leaked_final {",
        new: "        if false && leaked_final {",
        why: "ignore leaked final artifact on non-success exit",
    },
    // crates/krino-export/src/bin/krino-export-worker.rs (m56-m70, m76-m78)
    Mutant {
        id: "m56",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    if name.is_empty()\n        || name.starts_with('.')",
        new: "    if name.is_empty()\n        || false",
        why: "allow dot-prefixed output filename in worker",
    },
    Mutant {
        id: "m57",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        if !allowed.contains(&tok.as_str()) {",
        new: "        if false && !allowed.contains(&tok.as_str()) {",
        why: "accept unknown worker CLI flag",
    },
    Mutant {
        id: "m58",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        if map.contains_key(tok) {",
        new: "        if false && map.contains_key(tok) {",
        why: "accept duplicate worker CLI flag",
    },
    Mutant {
        id: "m59",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        .env_clear()\n        .env(\"LEAN_SYSROOT\", tc_root)",
        new: "        .env(\"LEAN_SYSROOT\", tc_root)",
        why: "omit env_clear() when spawning lean/leanexport",
    },
    Mutant {
        id: "m60",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        .env(\"LEAN_ABORT_ON_PANIC\", \"1\")\n",
        new: "",
        why: "omit LEAN_ABORT_ON_PANIC=1 in clean_command",
    },
    Mutant {
        id: "m61",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        .env(\n            \"LEAN_NUM_THREADS\",\n            cfg.budget.parallelism.max(1).to_string(),\n        )\n",
        new: "",
        why: "omit LEAN_NUM_THREADS for leanexport",
    },
    Mutant {
        id: "m62",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        if compile_status.code().is_some() {\n            let _ = write_report(\"final elaboration_error\\n\");\n            return exit_code(WORKER_EXIT_ELAB_ERROR);",
        new: "        if compile_status.code().is_some() {\n            return exit_code(WORKER_EXIT_ELAB_ERROR);",
        why: "omit final elaboration_error structured report on lean failure",
    },
    Mutant {
        id: "m63",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "                if next > cfg.max_bytes {",
        new: "                if false && next > cfg.max_bytes {",
        why: "disable export byte limit in worker stream loop",
    },
    Mutant {
        id: "m64",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "            1,\n            tmp_file,\n        );\n    }\n    if total == 0 || last_byte != Some(b'\\n') {",
        new: "            status.code().unwrap_or(1),\n            tmp_file,\n        );\n    }\n    if total == 0 || last_byte != Some(b'\\n') {",
        why: "forward raw leanexport exit code instead of isolating to 1",
    },
    Mutant {
        id: "m65",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    if total == 0 || last_byte != Some(b'\\n') {",
        new: "    if total == 0 {",
        why: "allow export output missing trailing LF",
    },
    Mutant {
        id: "m66",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "        return exit_code(WORKER_EXIT_SPAN_EXTRACTOR_ERROR);\n    }\n\n    let size = match fs::symlink_metadata(&tmp_path)",
        new: "        return exit_code(status.code().unwrap_or(1));\n    }\n\n    let size = match fs::symlink_metadata(&tmp_path)",
        why: "forward raw span extractor exit code instead of WORKER_EXIT_SPAN_EXTRACTOR_ERROR",
    },
    Mutant {
        id: "m67",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    if size == 0 || size > cfg.max_bytes {",
        new: "    if false && (size == 0 || size > cfg.max_bytes) {",
        why: "skip span report size bound check in worker",
    },
    Mutant {
        id: "m68",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    if let Err(e) = write_report(&format!(\"final ok export={out_file} size={size}\\n\")) {\n        let _ = fs::remove_file(final_path);\n        eprintln!(\"write structured report failed: {e}\");\n        return exit_code(1);\n    }",
        new: "    let _ = (final_path, out_file, size);",
        why: "omit final ok structured report in finish_handoff",
    },
    Mutant {
        id: "m69",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    if !out_bytes.is_empty() {\n        combined.extend_from_slice(&out_bytes);\n    }",
        new: "    if false && !out_bytes.is_empty() {\n        combined.extend_from_slice(&out_bytes);\n    }",
        why: "drop stdout diagnostics in run_command_bounded",
    },
    Mutant {
        id: "m70",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "            eprintln!(\"unknown krino-export-worker mode {other:?}\");\n            exit_code(WORKER_EXIT_USAGE)",
        new: "            eprintln!(\"unknown krino-export-worker mode {other:?}\");\n            ExitCode::SUCCESS",
        why: "exit 0 on unknown worker mode",
    },
    // New hardening mutants (m71-m78)
    Mutant {
        id: "m71",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "                ((code.contains(\"#[\") || code.contains(\"#![\") || code.contains(\"cfg_attr(\"))",
        new: "                ((code.contains(\"#[\") || code.contains(\"#![\"))",
        why: "drop nested cfg_attr(..., ignore) line detection",
    },
    Mutant {
        id: "m72",
        suite: Suite::Xtask,
        file: "xtask/src/corpus.rs",
        old: "            if !raw_attr_ignore && !code_attr_ignore {",
        new: "            if !code_attr_ignore {",
        why: "drop conservative raw_attr_ignore check for raw strings",
    },
    Mutant {
        id: "m73",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/lib.rs",
        old: "        .memory_hard_bytes\n        .or(budget.memory_soft_bytes)",
        new: "        .memory_hard_bytes",
        why: "ignore memory_soft_bytes fallback in budget_memory_mb",
    },
    Mutant {
        id: "m74",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    if unconsumed && layer.terminal(job_id).is_none() {",
        new: "    if false && unconsumed && layer.terminal(job_id).is_none() {",
        why: "skip unwired ExportDispatch detection",
    },
    Mutant {
        id: "m75",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/runner.rs",
        old: "    if cancel.load(Ordering::Acquire) {\n        return Err(ExportRunError::JobFailed {",
        new: "    if false && cancel.load(Ordering::Acquire) {\n        return Err(ExportRunError::JobFailed {",
        why: "skip pre-stage cancellation check",
    },
    Mutant {
        id: "m76",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    let script_file = \"krino-extract-proof-spans.lean\";",
        new: "    let script_file = \"krino_extract_proof_spans.lean\";",
        why: "revert helper script name to colliding identifier",
    },
    Mutant {
        id: "m77",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "    head.extend_from_slice(&tail);",
        new: "    let _ = tail;",
        why: "drop tail retention in drain_bounded",
    },
    Mutant {
        id: "m78",
        suite: Suite::KrinoExport,
        file: "crates/krino-export/src/bin/krino-export-worker.rs",
        old: "            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))",
        new: "            .all(|b| !matches!(b, b'/' | b'\\\\' | b'\\0'))",
        why: "allow whitespace and newline characters in worker output filename",
    },
];

enum Verdict {
    Killed,
    Survived,
    Timeout,
    NotBuilt,
    Error,
}

impl Verdict {
    fn as_str(&self) -> &'static str {
        match self {
            Self::Killed => "KILLED",
            Self::Survived => "SURVIVED",
            Self::Timeout => "TIMEOUT",
            Self::NotBuilt => "NOT_BUILT",
            Self::Error => "ERROR",
        }
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn run_suite(
    work: &Path,
    target_dir: &Path,
    suite: Suite,
    timeout_secs: Option<u64>,
) -> (Verdict, String) {
    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let cargo_args: &[&str] = match suite {
        Suite::Xtask => &[
            "test",
            "--manifest-path",
            "xtask/Cargo.toml",
            "--locked",
            "--offline",
            "--no-fail-fast",
            "--bin",
            "xtask",
        ],
        Suite::KrinoCheck => &[
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-check",
            "--locked",
            "--offline",
            "--no-fail-fast",
            "--test",
            "rewrite_verify",
        ],
        Suite::KrinoExport => &[
            "test",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-export",
            "--locked",
            "--offline",
            "--no-fail-fast",
            "--lib",
            "--bins",
            "--test",
            "export_unit",
        ],
    };

    let mut cmd = if cfg!(target_os = "linux")
        && let Some(secs) = timeout_secs
    {
        let mut c = Command::new("timeout");
        c.args(["-k", "2", &secs.to_string()]);
        c.arg(&cargo_bin);
        c.args(cargo_args);
        c
    } else {
        let mut c = Command::new(&cargo_bin);
        c.args(cargo_args);
        c
    };

    let output = cmd
        .current_dir(work)
        .env("CARGO_TARGET_DIR", target_dir)
        .output()
        .expect("spawn cargo test");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    if output.status.code() == Some(124) {
        return (Verdict::Timeout, "timeout-124".to_owned());
    }
    if stderr.contains("could not compile") || stderr.contains("error[E") {
        let detail = stderr
            .lines()
            .find(|line| line.starts_with("error"))
            .unwrap_or("compile error")
            .to_owned();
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
    let tail = |s: &str| -> String {
        let mut chars: Vec<char> = s.chars().rev().take(200).collect();
        chars.reverse();
        chars.into_iter().collect()
    };
    let combined = format!(
        "status={} stderr={:?} stdout_tail={:?}",
        output.status,
        tail(&stderr),
        tail(&stdout),
    );
    (Verdict::Error, combined)
}

#[test]
fn run_export_statement_single_point_mutations() {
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

    for (name, suite) in [
        ("xtask", Suite::Xtask),
        ("krino-check", Suite::KrinoCheck),
        ("krino-export", Suite::KrinoExport),
    ] {
        let t0 = Instant::now();
        let (base, detail) = run_suite(&work, &target_dir, suite, None);
        let _ = writeln!(
            std::io::stderr(),
            "BASELINE\t{name}\t{}\t{:.1}s\t{detail}",
            base.as_str(),
            t0.elapsed().as_secs_f32()
        );
        assert!(
            matches!(base, Verdict::Survived),
            "baseline {name} tests failed: {} ({detail})",
            base.as_str()
        );
    }

    let mut killed = 0usize;
    let mut survived = 0usize;
    let mut timed_out = 0usize;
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
        let (verdict, detail) = run_suite(&work, &target_dir, mutant.suite, Some(30));
        fs::write(&path, &original).expect("restore original file");
        let elapsed = started.elapsed().as_secs_f32();
        match verdict {
            Verdict::Killed => killed += 1,
            Verdict::Survived => survived += 1,
            Verdict::Timeout => timed_out += 1,
            Verdict::NotBuilt => not_built += 1,
            Verdict::Error => errored += 1,
        }
        let line = format!(
            "{}\t{}\t{:.1}s\t{}\t{}\t{}",
            mutant.id,
            verdict.as_str(),
            elapsed,
            mutant.file,
            mutant.why,
            detail
        );
        let _ = writeln!(std::io::stderr(), "{line}");
        lines.push(line);
    }

    let _ = fs::remove_dir_all(&work);
    let summary = format!(
        "TOTAL={} KILLED={} SURVIVED={} TIMEOUT={} NOT_BUILT={} ERROR={} ELAPSED={:.1}s",
        MUTANTS.len(),
        killed,
        survived,
        timed_out,
        not_built,
        errored,
        started_all.elapsed().as_secs_f32()
    );
    let _ = writeln!(std::io::stderr(), "{summary}");
    panic!(
        "\nMUTATION_PROBE_REPORT_START\n{summary}\n{}\nMUTATION_PROBE_REPORT_END\n",
        lines.join("\n")
    );
}
