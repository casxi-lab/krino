#![forbid(unsafe_code)]

//! Verifies that the compiled constants in `krino_check::whitelist` match the
//! top-level pinned values in `toolchain/lean.toml`.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fs;
use std::path::Path;

use krino_check::whitelist::HeaderField;

const REQUIRED_KEYS: [(HeaderField, &str); 5] = [
    (HeaderField::ExporterName, "exporter"),
    (HeaderField::ExporterVersion, "exporter-version"),
    (HeaderField::FormatVersion, "export-format"),
    (HeaderField::LeanVersion, "version"),
    (HeaderField::LeanGithash, "commit"),
];

/// Parses top-level `key = "value"` string entries before the first `[section]`
/// header, failing on duplicate keys.
fn parse_top_level_strings(toml_text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut entries = BTreeMap::new();
    for (index, raw_line) in toml_text.lines().enumerate() {
        let line_no = index + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line.starts_with('[') {
            break;
        }
        let Some((raw_key, raw_val)) = line.split_once('=') else {
            continue;
        };
        let key = raw_key.trim();
        let val = raw_val.trim();
        let Some(unquoted) = val.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            continue;
        };
        match entries.entry(key.to_string()) {
            Entry::Occupied(_) => {
                return Err(format!(
                    "toolchain/lean.toml:{line_no}: duplicate top-level key `{key}`"
                ));
            }
            Entry::Vacant(vacant) => {
                vacant.insert(unquoted.to_string());
            }
        }
    }
    Ok(entries)
}

fn verify_whitelist_matches_toml(toml_text: &str) -> Result<(), String> {
    let entries = parse_top_level_strings(toml_text)?;
    for field in HeaderField::ALL {
        let (_, key) = REQUIRED_KEYS
            .iter()
            .find(|(f, _)| *f == field)
            .expect("every HeaderField is mapped to a toolchain/lean.toml key");
        let Some(pinned) = entries.get(*key) else {
            return Err(format!(
                "toolchain/lean.toml is missing top-level string key `{key}`"
            ));
        };
        if field.expected() != pinned {
            return Err(format!(
                "compiled whitelist {field} ({:?}) does not match toolchain/lean.toml `{key}` ({pinned:?})",
                field.expected()
            ));
        }
    }
    Ok(())
}

#[test]
fn compiled_whitelist_matches_toolchain_lean_toml() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../toolchain/lean.toml");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
    verify_whitelist_matches_toml(&text).unwrap();
}

#[test]
fn toml_pin_parser_rejects_missing_or_duplicate_keys() {
    let missing = "version = \"4.37.1\"\ncommit = \"abc\"\n";
    assert!(
        verify_whitelist_matches_toml(missing)
            .unwrap_err()
            .contains("missing top-level string key")
    );

    let duplicate = "\
exporter = \"lean4export\"
exporter = \"lean4export\"
exporter-version = \"3.1.0\"
export-format = \"3.1.0\"
version = \"4.37.1\"
commit = \"6be762c4573d467cf3159beda61a8e74cc269a36\"
";
    assert!(
        verify_whitelist_matches_toml(duplicate)
            .unwrap_err()
            .contains("duplicate top-level key `exporter`")
    );
}

#[test]
fn compiled_whitelist_rejects_mutation_of_every_pinned_key() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../toolchain/lean.toml");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
    let independent = [
        ("exporter", "meta.exporter.name"),
        ("exporter-version", "meta.exporter.version"),
        ("export-format", "meta.format.version"),
        ("version", "meta.lean.version"),
        ("commit", "meta.lean.githash"),
    ];
    for (key, expected_path) in independent {
        let prefix = format!("{key} = \"");
        let mut replaced = 0usize;
        let mutated: String = text
            .lines()
            .map(|line| {
                if let Some(rest) = line.strip_prefix(&prefix)
                    && let Some(val) = rest.strip_suffix('"')
                {
                    replaced += 1;
                    format!("{prefix}{val}-wrong\"\n")
                } else {
                    format!("{line}\n")
                }
            })
            .collect();
        assert_eq!(
            replaced, 1,
            "expected one top-level `{key}` entry in toolchain/lean.toml"
        );
        let err = verify_whitelist_matches_toml(&mutated).unwrap_err();
        assert!(
            err.contains("does not match")
                && err.contains(&format!("`{key}`"))
                && err.contains(expected_path),
            "unexpected error for `{key}` ({expected_path}): {err}"
        );
    }
}
