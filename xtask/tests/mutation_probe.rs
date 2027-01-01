use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

struct Mutant {
    id: &'static str,
    file: &'static str,
    old: &'static str,
    new: &'static str,
    why: &'static str,
}

const MUTANTS: &[Mutant] = &[
    // json.rs (m01-m10): parser extracted from header.rs and shared across header/jcs/export
    Mutant {
        id: "m01",
        file: "crates/krino-check/src/json.rs",
        old: "    if p.pos < p.bytes.len() {",
        new: "    if false && p.pos < p.bytes.len() {",
        why: "ignore trailing tokens after JSON value",
    },
    Mutant {
        id: "m02",
        file: "crates/krino-check/src/json.rs",
        old: "        if self.depth >= self.max_depth {",
        new: "        if self.depth > self.max_depth {",
        why: "off-by-one nesting depth cap",
    },
    Mutant {
        id: "m03",
        file: "crates/krino-check/src/json.rs",
        old: "        self.pos += 1;\n        self.depth -= 1;\n        Ok(())",
        new: "        self.pos += 1;\n        Ok(())",
        why: "leak container nesting depth across siblings",
    },
    Mutant {
        id: "m04",
        file: "crates/krino-check/src/json.rs",
        old: "            Some(b'0') => {\n                self.pos += 1;\n                if self.peek().is_some_and(|b| b.is_ascii_digit()) {",
        new: "            Some(b'0') => {\n                self.pos += 1;\n                if false && self.peek().is_some_and(|b| b.is_ascii_digit()) {",
        why: "allow leading zero in JSON number",
    },
    Mutant {
        id: "m05",
        file: "crates/krino-check/src/json.rs",
        old: "            match map.entry(key) {\n                Entry::Occupied(_) => Err(p.err(J::DuplicateKey, \"duplicate key\")),\n                Entry::Vacant(v) => {\n                    v.insert(val);\n                    Ok(())\n                }\n            }",
        new: "            map.insert(key, val);\n            Ok(())",
        why: "allow duplicate JSON object keys (last-wins)",
    },
    Mutant {
        id: "m06",
        file: "crates/krino-check/src/json.rs",
        old: "                0x00..=0x1F => return Err(self.err(J::MalformedJson, \"unescaped control byte\")),",
        new: "                0x00..=0x00 => return Err(self.err(J::MalformedJson, \"unescaped control byte\")),",
        why: "allow unescaped 0x01..=0x1F control bytes in JSON string",
    },
    Mutant {
        id: "m07",
        file: "crates/krino-check/src/json.rs",
        old: "                        if !(0xDC00..=0xDFFF).contains(&lo) {",
        new: "                        if false && !(0xDC00..=0xDFFF).contains(&lo) {",
        why: "accept non-low surrogate after high surrogate",
    },
    Mutant {
        id: "m08",
        file: "crates/krino-check/src/json.rs",
        old: "                    0xDC00..=0xDFFF => {\n                        return Err(self.err(J::LoneSurrogate, \"unpaired low surrogate\"));\n                    }",
        new: "                    0xFFFF..=0xFFFF => {\n                        return Err(self.err(J::LoneSurrogate, \"unpaired low surrogate\"));\n                    }",
        why: "accept unpaired low UTF-16 surrogate",
    },
    Mutant {
        id: "m09",
        file: "crates/krino-check/src/json.rs",
        old: "            c if (c as u32) < 0x20 => {",
        new: "            c if (c as u32) < 0x10 => {",
        why: "skip \\uXXXX escaping for 0x10..=0x1F control chars",
    },
    Mutant {
        id: "m10",
        file: "crates/krino-check/src/json.rs",
        old: "        [b'1'..=b'9', rest @ ..] => rest.iter().all(u8::is_ascii_digit),",
        new: "        [b'0'..=b'9', rest @ ..] => rest.iter().all(u8::is_ascii_digit),",
        why: "allow leading zero in is_nat_decimal",
    },
    // header.rs (m11-m15): refactored header verification and shared read_bounded_line
    Mutant {
        id: "m11",
        file: "crates/krino-check/src/header.rs",
        old: "        if avail.len() > rem {\n            return Err(LineError::TooLong);\n        }",
        new: "        if avail.len() >= rem {\n            return Err(LineError::TooLong);\n        }",
        why: "reject exact max_bytes line in read_bounded_line",
    },
    Mutant {
        id: "m12",
        file: "crates/krino-check/src/header.rs",
        old: "    if body.contains(&b'\\r') {",
        new: "    if false && body.contains(&b'\\r') {",
        why: "allow CR in export header line",
    },
    Mutant {
        id: "m13",
        file: "crates/krino-check/src/header.rs",
        old: "    if text.bytes().all(|b| b == b' ' || b == b'\\t') {",
        new: "    if text.is_empty() {",
        why: "allow whitespace-only export header line",
    },
    Mutant {
        id: "m14",
        file: "crates/krino-check/src/header.rs",
        old: "    if let Some(field) = header.first_mismatch() {",
        new: "    if false && let Some(field) = header.first_mismatch() {",
        why: "bypass header whitelist comparison",
    },
    Mutant {
        id: "m15",
        file: "crates/krino-check/src/header.rs",
        old: "    if let Some(k) = map.keys().find(|k| !allowed.contains(&k.as_str())) {",
        new: "    if false && let Some(k) = map.keys().find(|k| !allowed.contains(&k.as_str())) {",
        why: "allow unknown JSON keys in header object",
    },
    // sha256.rs (m16-m19): FIPS 180-4 hashing and strict hex digest parsing
    Mutant {
        id: "m16",
        file: "crates/krino-check/src/sha256.rs",
        old: "            b'a'..=b'f' => Ok(b - b'a' + 10),",
        new: "            b'a'..=b'f' => Ok(b - b'a' + 10),\n            b'A'..=b'F' => Ok(b - b'A' + 10),",
        why: "accept uppercase hex digits in Digest::from_hex",
    },
    Mutant {
        id: "m17",
        file: "crates/krino-check/src/sha256.rs",
        old: "        if bytes.len() != 64 {",
        new: "        if bytes.len() < 64 {",
        why: "accept >64-char hex strings in Digest::from_hex",
    },
    Mutant {
        id: "m18",
        file: "crates/krino-check/src/sha256.rs",
        old: "        if self.buf_len > 56 {",
        new: "        if self.buf_len >= 56 {",
        why: "corrupt SHA-256 56-byte block padding boundary",
    },
    Mutant {
        id: "m19",
        file: "crates/krino-check/src/sha256.rs",
        old: "            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);",
        new: "            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 4);",
        why: "corrupt SHA-256 message schedule shift",
    },
    // jcs.rs (m20-m26): RFC 8785 subset and raw-byte canonical verification
    Mutant {
        id: "m20",
        file: "crates/krino-check/src/jcs.rs",
        old: "    if raw.contains(&b'\\r') {",
        new: "    if false && raw.contains(&b'\\r') {",
        why: "skip CR rejection in verify_canonical_jcs_bytes",
    },
    Mutant {
        id: "m21",
        file: "crates/krino-check/src/jcs.rs",
        old: "    if raw != canon.as_bytes() {",
        new: "    if false && raw != canon.as_bytes() {",
        why: "skip raw-byte canonical equality check",
    },
    Mutant {
        id: "m22",
        file: "crates/krino-check/src/jcs.rs",
        old: "            if raw == \"-0\" {",
        new: "            if false && raw == \"-0\" {",
        why: "allow negative zero in JCS",
    },
    Mutant {
        id: "m23",
        file: "crates/krino-check/src/jcs.rs",
        old: "            if raw.contains(['.', 'e', 'E']) {",
        new: "            if false && raw.contains(['.', 'e', 'E']) {",
        why: "allow non-integer number lexemes in JCS",
    },
    Mutant {
        id: "m24",
        file: "crates/krino-check/src/jcs.rs",
        old: "            if !(JCS_MIN_SAFE_INT..=JCS_MAX_SAFE_INT).contains(&n) {",
        new: "            if false && !(JCS_MIN_SAFE_INT..=JCS_MAX_SAFE_INT).contains(&n) {",
        why: "allow integers outside +/- (2^53 - 1) in JCS",
    },
    Mutant {
        id: "m25",
        file: "crates/krino-check/src/jcs.rs",
        old: "                if !key.is_ascii() {",
        new: "                if false && !key.is_ascii() {",
        why: "allow non-ASCII object keys in JCS",
    },
    Mutant {
        id: "m26",
        file: "crates/krino-check/src/jcs.rs",
        old: "            if !json::is_nat_decimal(raw.strip_prefix('-').unwrap_or(raw)) {",
        new: "            if false && !json::is_nat_decimal(raw.strip_prefix('-').unwrap_or(raw)) {",
        why: "skip integer syntax validation in canonicalize_value",
    },
    // export.rs (m27-m56): streaming body schema, sequential indices, safety, closure, targets
    Mutant {
        id: "m27",
        file: "crates/krino-check/src/export.rs",
        old: "        && !target.chars().any(char::is_control)\n        && target.split('.').all(|seg| !seg.is_empty())",
        new: "        && target.split('.').all(|seg| !seg.is_empty())",
        why: "allow control characters in target constant name",
    },
    Mutant {
        id: "m28",
        file: "crates/krino-check/src/export.rs",
        old: "    req(!targets.is_empty(), E::EmptyTargets, \"targets is empty\")?;",
        new: "    req(true, E::EmptyTargets, \"targets is empty\")?;",
        why: "allow empty target list",
    },
    Mutant {
        id: "m29",
        file: "crates/krino-check/src/export.rs",
        old: "        req(seen.insert(t), E::DuplicateTarget, msg())?;",
        new: "        let _ = seen.insert(t);\n        req(true, E::DuplicateTarget, msg())?;",
        why: "allow duplicate targets",
    },
    Mutant {
        id: "m30",
        file: "crates/krino-check/src/export.rs",
        old: "    req(st.decls > 0, E::EmptyExport, \"zero declarations\")?;",
        new: "    req(true, E::EmptyExport, \"zero declarations\")?;",
        why: "allow export with zero declarations",
    },
    Mutant {
        id: "m31",
        file: "crates/krino-check/src/export.rs",
        old: "        let ok = st.is_target_declared(t);\n        req(ok, E::MissingTarget, format!(\"target {t:?}\"))?;",
        new: "        let _ = st.is_target_declared(t);\n        req(true, E::MissingTarget, format!(\"target {t:?}\"))?;",
        why: "skip MissingTarget check",
    },
    Mutant {
        id: "m32",
        file: "crates/krino-check/src/export.rs",
        old: "        if !buf.is_empty() && self.bytes >= self.max {",
        new: "        if !buf.is_empty() && self.bytes > self.max {",
        why: "silently truncate instead of TotalSizeExceeded at max_total_bytes",
    },
    Mutant {
        id: "m33",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(idx >= exp, E::DuplicateIndex)?;",
        new: "        self.ok(true, E::DuplicateIndex)?;",
        why: "turn DuplicateIndex into NonSequentialIndex",
    },
    Mutant {
        id: "m34",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(idx == exp, E::NonSequentialIndex)?;",
        new: "        self.ok(true, E::NonSequentialIndex)?;",
        why: "allow non-sequential gap in table index",
    },
    Mutant {
        id: "m35",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(anon || idx != 0, E::InvalidSchema)?;",
        new: "        self.ok(anon || true, E::InvalidSchema)?;",
        why: "allow anonymous name index 0 where non-anonymous required",
    },
    Mutant {
        id: "m36",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(idx < self.next_il, E::DanglingIndex)",
        new: "        self.ok(idx <= self.next_il, E::DanglingIndex)",
        why: "allow off-by-one dangling level index",
    },
    Mutant {
        id: "m37",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(!body.contains(&b'\\r'), E::CarriageReturn)?;",
        new: "        self.ok(true, E::CarriageReturn)?;",
        why: "allow CR in export body line",
    },
    Mutant {
        id: "m38",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(!map.contains_key(\"meta\"), E::UnexpectedMeta)?;",
        new: "        self.ok(true, E::UnexpectedMeta)?;",
        why: "skip UnexpectedMeta on line >= 2",
    },
    Mutant {
        id: "m39",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(!map.contains_key(\"mdata\"), E::UnsupportedMData)?;",
        new: "        self.ok(true, E::UnsupportedMData)?;",
        why: "skip UnsupportedMData rejection",
    },
    Mutant {
        id: "m40",
        file: "crates/krino-check/src/export.rs",
        old: "                    self.ok(json::is_nat_decimal(&s), E::InvalidSchema)?;",
        new: "                    self.ok(true, E::InvalidSchema)?;",
        why: "allow malformed natVal string",
    },
    Mutant {
        id: "m41",
        file: "crates/krino-check/src/export.rs",
        old: "                n.const_ref = self.o_name(&mut o, \"typeName\", false)?;",
        new: "                let _ = self.o_name(&mut o, \"typeName\", false)?;",
        why: "skip proj.typeName constant closure check",
    },
    Mutant {
        id: "m42",
        file: "crates/krino-check/src/export.rs",
        old: "            let lok = (!n.needs_nat || self.lit_ok[0])\n                && (!n.needs_str || (self.lit_ok[1] && self.lit_ok[2]));",
        new: "            let lok = (!n.needs_str || (self.lit_ok[1] && self.lit_ok[2]));",
        why: "skip implicit Nat dependency on natVal",
    },
    Mutant {
        id: "m43",
        file: "crates/krino-check/src/export.rs",
        old: "                && (!n.needs_str || (self.lit_ok[1] && self.lit_ok[2]));",
        new: "                && (!n.needs_str || self.lit_ok[2]);",
        why: "skip implicit Char.ofNat dependency on strVal",
    },
    Mutant {
        id: "m44",
        file: "crates/krino-check/src/export.rs",
        old: "                && (!n.needs_str || (self.lit_ok[1] && self.lit_ok[2]));",
        new: "                && (!n.needs_str || self.lit_ok[1]);",
        why: "skip implicit String.ofList dependency on strVal",
    },
    Mutant {
        id: "m45",
        file: "crates/krino-check/src/export.rs",
        old: "        let fresh = self.declared.insert(cid);\n        self.okm(fresh, E::DuplicateDeclaration, format!(\"id {cid}\"))?;",
        new: "        let _ = self.declared.insert(cid);",
        why: "allow duplicate constant declaration in register",
    },
    Mutant {
        id: "m46",
        file: "crates/krino-check/src/export.rs",
        old: "            \"axiom\" => self.ok(!self.bad(o.bool(\"isUnsafe\"))?, E::UnsafeDeclaration)?,",
        new: "            \"axiom\" => { let _ = self.bad(o.bool(\"isUnsafe\"))?; }",
        why: "allow unsafe axiom",
    },
    Mutant {
        id: "m47",
        file: "crates/krino-check/src/export.rs",
        old: "                        \"safe\" => {}\n                        \"unsafe\" | \"partial\" => return Err(lerr(self.line, E::UnsafeDeclaration)),",
        new: "                        \"safe\" | \"partial\" => {}\n                        \"unsafe\" => return Err(lerr(self.line, E::UnsafeDeclaration)),",
        why: "allow partial def",
    },
    Mutant {
        id: "m48",
        file: "crates/krino-check/src/export.rs",
        old: "                        \"safe\" => {}\n                        \"unsafe\" | \"partial\" => return Err(lerr(self.line, E::UnsafeDeclaration)),",
        new: "                        \"safe\" | \"unsafe\" => {}\n                        \"partial\" => return Err(lerr(self.line, E::UnsafeDeclaration)),",
        why: "allow unsafe def",
    },
    Mutant {
        id: "m49",
        file: "crates/krino-check/src/export.rs",
        old: "                } else if kind == \"opaque\" {\n                    self.ok(!self.bad(o.bool(\"isUnsafe\"))?, E::UnsafeDeclaration)?;\n                }",
        new: "                } else if kind == \"opaque\" {\n                    let _ = self.bad(o.bool(\"isUnsafe\"))?;\n                }",
        why: "allow unsafe opaque",
    },
    Mutant {
        id: "m50",
        file: "crates/krino-check/src/export.rs",
        old: "        self.settle(ty)?;\n        self.settle(val_expr)?;",
        new: "        self.settle(val_expr)?;",
        why: "skip settling simple declaration type expression",
    },
    Mutant {
        id: "m51",
        file: "crates/krino-check/src/export.rs",
        old: "        self.settle(ty)?;\n        self.settle(val_expr)?;",
        new: "        self.settle(ty)?;",
        why: "skip settling simple declaration value expression",
    },
    Mutant {
        id: "m52",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(!types.is_empty(), E::InvalidSchema)?;",
        new: "        self.ok(true, E::InvalidSchema)?;",
        why: "allow inductive record with empty types array",
    },
    Mutant {
        id: "m53",
        file: "crates/krino-check/src/export.rs",
        old: "                self.ok(!self.bad(x.bool(\"isUnsafe\"))?, E::UnsafeDeclaration)?;",
        new: "                let _ = self.bad(x.bool(\"isUnsafe\"))?;",
        why: "allow unsafe inductive type/ctor/rec",
    },
    Mutant {
        id: "m54",
        file: "crates/krino-check/src/export.rs",
        old: "        crefs.into_iter().try_for_each(|cid| {\n            self.okm(\n                self.declared.contains(&cid),\n                E::UndeclaredConstant,\n                format!(\"id {cid}\"),\n            )\n        })?;",
        new: "        let _ = crefs;",
        why: "skip inductive block constant-reference check",
    },
    Mutant {
        id: "m55",
        file: "crates/krino-check/src/export.rs",
        old: "        erefs\n            .into_iter()\n            .chain(rhs_erefs)\n            .try_for_each(|e| self.settle(e))?;",
        new: "        erefs.into_iter().try_for_each(|e| self.settle(e))?;",
        why: "skip settling inductive recursor rule rhs expressions",
    },
    Mutant {
        id: "m56",
        file: "crates/krino-check/src/export.rs",
        old: "            let Some(&next) = self.intern.get(&(cur, key)) else {\n                return false;\n            };",
        new: "            let Some(&next) = self.intern.get(&(cur, key)).or_else(|| self.intern.get(&(cur, NameSeg::Str(seg.to_string())))) else {\n                return false;\n            };",
        why: "allow string segment fallback for decimal target segment",
    },
    // seal.rs (m57-m83): .olean dual defense, manifest schema, copy/reverify SHA-256, no-follow, cleanup
    Mutant {
        id: "m57",
        file: "crates/krino-check/src/seal.rs",
        old: "        lower == \".olean\" || lower.ends_with(\".olean\") || lower.contains(\".olean.\")",
        new: "        lower == \".olean\" || lower.ends_with(\".olean\")",
        why: "miss .olean.server / .olean.private path pattern",
    },
    Mutant {
        id: "m58",
        file: "crates/krino-check/src/seal.rs",
        old: "        let lower = name.to_string_lossy().to_ascii_lowercase();",
        new: "        let lower = name.to_string_lossy().into_owned();",
        why: "make .olean path matching case-sensitive",
    },
    Mutant {
        id: "m59",
        file: "crates/krino-check/src/seal.rs",
        old: "        inv(self.schema == SEAL_SCHEMA, \"schema\")?;",
        new: "        inv(true, \"schema\")?;",
        why: "accept wrong seal manifest schema",
    },
    Mutant {
        id: "m60",
        file: "crates/krino-check/src/seal.rs",
        old: "        inv(h.first_mismatch().is_none(), \"header\")?;",
        new: "        inv(true, \"header\")?;",
        why: "accept non-whitelisted header inside seal manifest",
    },
    Mutant {
        id: "m61",
        file: "crates/krino-check/src/seal.rs",
        old: "            self.toolchain_version == h.lean_version && self.toolchain_githash == h.lean_githash,",
        new: "            true,",
        why: "skip toolchain vs header equality in seal manifest",
    },
    Mutant {
        id: "m62",
        file: "crates/krino-check/src/seal.rs",
        old: "            inv(st.file != self.proof.file, \"statement.file\")?;",
        new: "            inv(true, \"statement.file\")?;",
        why: "allow identical proof and statement filenames in manifest",
    },
    Mutant {
        id: "m63",
        file: "crates/krino-check/src/seal.rs",
        old: "            inv(\n                self.statement.is_some(),\n                \"rewrite_spans requires statement export\",\n            )?;",
        new: "            inv(true, \"rewrite_spans requires statement export\")?;",
        why: "allow rewrite_spans when statement is absent",
    },
    Mutant {
        id: "m64",
        file: "crates/krino-check/src/seal.rs",
        old: "                && spans.windows(2).all(|w| w[0].end <= w[1].start);",
        new: "                && true;",
        why: "allow overlapping rewrite_spans",
    },
    Mutant {
        id: "m65",
        file: "crates/krino-check/src/seal.rs",
        old: "            self.compression.is_none(),",
        new: "            true,",
        why: "accept unsupported compression in seal manifest",
    },
    Mutant {
        id: "m66",
        file: "crates/krino-check/src/seal.rs",
        old: "        req(!bytes.starts_with(OLEAN_MAGIC), S::OleanMagicRejected, file)?;",
        new: "        req(true, S::OleanMagicRejected, file)?;",
        why: "skip .olean magic check in seal_export_bundle",
    },
    Mutant {
        id: "m67",
        file: "crates/krino-check/src/seal.rs",
        old: "        ensure_dir(&self.private_dir, false)?;",
        new: "        // skipped private_dir check",
        why: "skip private_dir symlink check in reverify_after_check",
    },
    Mutant {
        id: "m68",
        file: "crates/krino-check/src/seal.rs",
        old: "        reqp(digest == self.seal_digest, S::SealDigestMismatch, mp)?;",
        new: "        let _ = digest;\n        reqp(true, S::SealDigestMismatch, mp)?;",
        why: "skip manifest seal digest check in reverify_after_check",
    },
    Mutant {
        id: "m69",
        file: "crates/krino-check/src/seal.rs",
        old: "            reqp(b == e.bytes && d == e.sha256, S::ExportMismatch, p)?;",
        new: "            let _ = d;\n            reqp(b == e.bytes, S::ExportMismatch, p)?;",
        why: "compare only byte length without SHA-256 in reverify_after_check",
    },
    Mutant {
        id: "m70",
        file: "crates/krino-check/src/seal.rs",
        old: "    reqp(dm, S::SealDigestMismatch, manifest_path)?;",
        new: "    let _ = dm;\n    reqp(true, S::SealDigestMismatch, manifest_path)?;",
        why: "skip expected_seal_digest check in open_for_check",
    },
    Mutant {
        id: "m71",
        file: "crates/krino-check/src/seal.rs",
        old: "                e.bytes <= limits.max_total_bytes,",
        new: "                true,",
        why: "skip manifest entry max_total_bytes cap in open_for_check",
    },
    Mutant {
        id: "m72",
        file: "crates/krino-check/src/seal.rs",
        old: "            reqp(b == e.bytes && d == e.sha256, S::ExportMismatch, &src_p)?;",
        new: "            let _ = d;\n            reqp(b == e.bytes, S::ExportMismatch, &src_p)?;",
        why: "compare only byte length without SHA-256 during copy in open_for_check",
    },
    Mutant {
        id: "m73",
        file: "crates/krino-check/src/seal.rs",
        old: "                && v.lines == e.lines",
        new: "                && true",
        why: "skip manifest line-count check after re-validation",
    },
    Mutant {
        id: "m74",
        file: "crates/krino-check/src/seal.rs",
        old: "            let mut r = BufReader::new(open_no_follow(&dst_p)?);\n            let v = export::validate_export_stream(&mut r, &tgs, limits)\n                .map_err(|err| SealError::new(S::ExportValidation(err.kind()), err.to_string()))?;\n            let ok = v.header == manifest.header\n                && v.bytes == e.bytes\n                && v.lines == e.lines\n                && v.sha256 == e.sha256;\n            reqp(ok, S::ExportMismatch, &dst_p)?;",
        new: "            let _ = &tgs;",
        why: "skip re-validating copied export stream in open_for_check",
    },
    Mutant {
        id: "m75",
        file: "crates/krino-check/src/seal.rs",
        old: "                mlen < 5 || &magic != OLEAN_MAGIC,",
        new: "                true,",
        why: "skip .olean magic check in stream_hash_no_olean",
    },
    Mutant {
        id: "m76",
        file: "crates/krino-check/src/seal.rs",
        old: "        reqp(total <= max_bytes, over_kind, src_path)?;",
        new: "        let _ = (max_bytes, over_kind);",
        why: "skip max_bytes cap in stream_hash_no_olean",
    },
    Mutant {
        id: "m77",
        file: "crates/krino-check/src/seal.rs",
        old: "        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);",
        new: "        opts.custom_flags(libc::O_NONBLOCK);",
        why: "drop O_NOFOLLOW from Unix open_no_follow",
    },
    Mutant {
        id: "m78",
        file: "crates/krino-check/src/seal.rs",
        old: "        if e.raw_os_error() == Some(libc::ELOOP) {",
        new: "        if false && e.raw_os_error() == Some(libc::ELOOP) {",
        why: "skip ELOOP to SymlinkRejected mapping",
    },
    Mutant {
        id: "m79",
        file: "crates/krino-check/src/seal.rs",
        old: "        reqp(!ft.is_dir(), S::DirectoryRejected, path)?;",
        new: "        reqp(true, S::DirectoryRejected, path)?;",
        why: "skip DirectoryRejected check in open_no_follow",
    },
    Mutant {
        id: "m80",
        file: "crates/krino-check/src/seal.rs",
        old: "        reqp(ft.is_file(), S::NotRegularFile, path)",
        new: "        let _ = ft;\n        reqp(true, S::NotRegularFile, path)",
        why: "skip regular-file check in open_no_follow (allows FIFO)",
    },
    Mutant {
        id: "m81",
        file: "crates/krino-check/src/seal.rs",
        old: "    res.inspect_err(|_| {\n        let _ = fs::remove_file(path);\n    })?;",
        new: "    res?;",
        why: "skip partial-file unlink on post-create failure in write_new_file_with",
    },
    Mutant {
        id: "m82",
        file: "crates/krino-check/src/seal.rs",
        old: "        remove_private_dir(&dir).map_err(|e| io_err(&dir, e))",
        new: "        let _ = remove_private_dir(&dir);\n        Ok(())",
        why: "swallow cleanup error in CheckedHandoff::close",
    },
    Mutant {
        id: "m83",
        file: "crates/krino-check/src/seal.rs",
        old: "        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);",
        new: "        opts.custom_flags(libc::O_NOFOLLOW);",
        why: "drop O_NONBLOCK from Unix open_no_follow (blocks on FIFO)",
    },
    // Expanded single-point mutations (m84-m103)
    Mutant {
        id: "m84",
        file: "crates/krino-check/src/json.rs",
        old: "        (map.len() == n && map.keys().all(|k| keys.split(' ').any(|r| r == k))).then_some(Self(map))",
        new: "        let _ = n;\n        Some(Self(map))",
        why: "skip unknown-key enforcement in JsonObj::exact",
    },
    Mutant {
        id: "m85",
        file: "crates/krino-check/src/header.rs",
        old: "    let mut exp = take_obj(&mut m, \"exporter\", \"meta\", &[\"name\", \"version\"])?;\n    let exporter_name = take_str(&mut exp, \"name\", \"meta.exporter\")?;\n    let exporter_version = take_str(&mut exp, \"version\", \"meta.exporter\")?;\n    let mut fmt = take_obj(&mut m, \"format\", \"meta\", &[\"version\"])?;\n    let format_version = take_str(&mut fmt, \"version\", \"meta.format\")?;\n    let mut lean = take_obj(&mut m, \"lean\", \"meta\", &[\"version\", \"githash\"])?;\n    let lean_version = take_str(&mut lean, \"version\", \"meta.lean\")?;\n    let lean_githash = take_str(&mut lean, \"githash\", \"meta.lean\")?;",
        new: "    let mut exp = take_obj(&mut m, \"exporter\", \"meta\", &[\"name\", \"version\"])?;\n    let mut fmt = take_obj(&mut m, \"format\", \"meta\", &[\"version\"])?;\n    let mut lean = take_obj(&mut m, \"lean\", \"meta\", &[\"version\", \"githash\"])?;\n    let exporter_name = take_str(&mut exp, \"name\", \"meta.exporter\")?;\n    let exporter_version = take_str(&mut exp, \"version\", \"meta.exporter\")?;\n    let format_version = take_str(&mut fmt, \"version\", \"meta.format\")?;\n    let lean_version = take_str(&mut lean, \"version\", \"meta.lean\")?;\n    let lean_githash = take_str(&mut lean, \"githash\", \"meta.lean\")?;",
        why: "change multi-error extraction precedence in extract_header",
    },
    Mutant {
        id: "m86",
        file: "crates/krino-check/src/export.rs",
        old: "                Err(_) => self.io_failed = true,",
        new: "                Err(_) => {}",
        why: "swallow inner fill_buf error during CountingReader::consume",
    },
    Mutant {
        id: "m87",
        file: "crates/krino-check/src/export.rs",
        old: "        self.ok(rec.0.len() == 1, E::InvalidSchema)?;",
        new: "        self.ok(rec.0.len() >= 1, E::InvalidSchema)?;",
        why: "allow extra key on table record root in take_idx",
    },
    Mutant {
        id: "m88",
        file: "crates/krino-check/src/export.rs",
        old: "        if map.len() != 1 {",
        new: "        if map.is_empty() {",
        why: "allow extra key on declaration record root",
    },
    Mutant {
        id: "m89",
        file: "crates/krino-check/src/export.rs",
        old: "                            self.bad(u32::try_from(n).ok())?;",
        new: "                            let _ = n;",
        why: "skip u32 upper bound on def hints.regular",
    },
    Mutant {
        id: "m90",
        file: "crates/krino-check/src/export.rs",
        old: "            crefs.extend(self.o_names(&mut t, \"all\")?);",
        new: "            let _ = self.o_names(&mut t, \"all\")?;",
        why: "skip inductive types[].all declared check",
    },
    Mutant {
        id: "m91",
        file: "crates/krino-check/src/export.rs",
        old: "            crefs.extend(self.o_names(&mut t, \"ctors\")?);",
        new: "            let _ = self.o_names(&mut t, \"ctors\")?;",
        why: "skip inductive types[].ctors declared check",
    },
    Mutant {
        id: "m92",
        file: "crates/krino-check/src/export.rs",
        old: "            crefs.push(self.o_name(&mut c, \"induct\", false)?);",
        new: "            let _ = self.o_name(&mut c, \"induct\", false)?;",
        why: "skip inductive ctors[].induct declared check",
    },
    Mutant {
        id: "m93",
        file: "crates/krino-check/src/export.rs",
        old: "            crefs.extend(self.o_names(&mut r, \"all\")?);",
        new: "            let _ = self.o_names(&mut r, \"all\")?;",
        why: "skip inductive recs[].all declared check",
    },
    Mutant {
        id: "m94",
        file: "crates/krino-check/src/seal.rs",
        old: "            o.len() <= MAX_MANIFEST_BYTES,",
        new: "            true,",
        why: "skip MAX_MANIFEST_BYTES check in to_canonical_json",
    },
    Mutant {
        id: "m95",
        file: "crates/krino-check/src/seal.rs",
        old: "        let dir = ensure_dir(&self.private_dir, false)?;\n        remove_private_dir(&dir).map_err(|e| io_err(&dir, e))",
        new: "        remove_private_dir(&self.private_dir).map_err(|e| io_err(&self.private_dir, e))",
        why: "skip ensure_dir symlink check in CheckedHandoff::close",
    },
    Mutant {
        id: "m96",
        file: "crates/krino-check/src/seal.rs",
        old: "    if res.is_err() {\n        let _ = remove_private_dir(&priv_dir);\n    }",
        new: "    if false && res.is_err() {\n        let _ = remove_private_dir(&priv_dir);\n    }",
        why: "skip private_dir cleanup on open_for_check failure",
    },
    Mutant {
        id: "m97",
        file: "crates/krino-check/src/seal.rs",
        old: "    let norm: PathBuf = path.components().collect();",
        new: "    let norm: PathBuf = path.to_path_buf();",
        why: "skip trailing-slash path normalization in ensure_dir",
    },
    Mutant {
        id: "m98",
        file: "crates/krino-check/src/seal.rs",
        old: "fn validate_entry(e: &ExportFileEntry) -> Result<(), SealError> {\n    validate_filename(&e.file)?;",
        new: "fn validate_entry(e: &ExportFileEntry) -> Result<(), SealError> {",
        why: "skip validate_filename gate in validate_entry",
    },
    Mutant {
        id: "m99",
        file: "crates/krino-check/src/seal.rs",
        old: "        || name.chars().any(char::is_control);",
        new: "        || name.bytes().any(|b| b < 0x20 || b == 0x7F);",
        why: "allow C1 control characters in validate_filename",
    },
    Mutant {
        id: "m100",
        file: "crates/krino-check/src/seal.rs",
        old: "    req(ok, S::InvalidManifest, format!(\"filename {name:?}\"))?;",
        new: "    let _ = ok;\n    req(true, S::InvalidManifest, format!(\"filename {name:?}\"))?;",
        why: "skip filename validation in validate_filename",
    },
    Mutant {
        id: "m101",
        file: "crates/krino-check/src/seal.rs",
        old: "    req(ok, S::InvalidManifest, format!(\"filename {name:?}\"))?;\n    reqp(!is_forbidden_olean_path(path), S::OleanPathRejected, path)",
        new: "    req(ok, S::InvalidManifest, format!(\"filename {name:?}\"))?;\n    reqp(true, S::OleanPathRejected, path)",
        why: "skip .olean path check in validate_filename",
    },
    Mutant {
        id: "m102",
        file: "crates/krino-check/src/seal.rs",
        old: "    let ok = (1..=MAX_SAFE_U64).contains(&e.bytes) && (2..=MAX_SAFE_U64).contains(&e.lines);",
        new: "    let ok = (0..=MAX_SAFE_U64).contains(&e.bytes) && (2..=MAX_SAFE_U64).contains(&e.lines);",
        why: "allow zero bytes in validate_entry",
    },
    Mutant {
        id: "m103",
        file: "crates/krino-check/src/seal.rs",
        old: "    let ok = (1..=MAX_SAFE_U64).contains(&e.bytes) && (2..=MAX_SAFE_U64).contains(&e.lines);",
        new: "    let ok = (1..=MAX_SAFE_U64).contains(&e.bytes) && (0..=MAX_SAFE_U64).contains(&e.lines);",
        why: "allow fewer than 2 lines in validate_entry",
    },
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask parent")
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

fn run_suite(work: &Path, target_dir: &Path) -> (Verdict, String) {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut cmd = if cfg!(target_os = "linux") {
        let mut c = Command::new("timeout");
        c.args(["-k", "2", "25"]).arg(&cargo);
        c
    } else {
        Command::new(&cargo)
    };
    cmd.current_dir(work)
        .env("CARGO_TARGET_DIR", target_dir)
        .env("CARGO_TERM_COLOR", "never")
        .args([
            "test",
            "--no-fail-fast",
            "--offline",
            "--locked",
            "--manifest-path",
            "crates/Cargo.toml",
            "-p",
            "krino-check",
        ]);
    let output = cmd.output().expect("spawn cargo test");
    if output.status.code() == Some(124) {
        return (Verdict::Killed, "timeout(25s)".to_string());
    }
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
fn run_closure_sealing_single_point_mutations() {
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

    let (base_check, check_detail) = run_suite(&work, &target_dir);
    assert!(
        matches!(base_check, Verdict::Survived),
        "baseline krino-check tests failed: {} ({check_detail})",
        base_check.as_str()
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
        let (verdict, detail) = run_suite(&work, &target_dir);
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
