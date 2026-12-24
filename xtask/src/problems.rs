//! The problems that a check finds, each at a place in a tracked file.

use std::collections::BTreeSet;
use std::fmt;

/// A problem at a line of a file, or in the whole file when `line` is 0.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Problem {
    path: String,
    line: usize,
    message: String,
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            0 => write!(f, "{}: {}", self.path, self.message),
            line => write!(f, "{}:{line}: {}", self.path, self.message),
        }
    }
}

/// Problems without repeats, sorted by path and then by line.
#[derive(Debug, Default)]
pub struct Problems(BTreeSet<Problem>);

impl Problems {
    pub fn add(&mut self, path: &str, line: usize, message: impl Into<String>) {
        self.0.insert(Problem {
            path: path.to_string(),
            line,
            message: message.into(),
        });
    }

    /// The problems as text, `<path>[:<line>]: <message>`.
    pub fn list(&self) -> Vec<String> {
        self.0.iter().map(Problem::to_string).collect()
    }

    /// Fails with every problem on a line of its own, if there is one.
    pub fn result(&self) -> Result<(), String> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(self.list().join("\n"))
        }
    }
}

/// The line of the byte at `offset` in `text`, counted from 1.
pub fn line_of(text: &str, offset: usize) -> usize {
    let before = &text.as_bytes()[..offset.min(text.len())];
    before.iter().filter(|&&byte| byte == b'\n').count() + 1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn problems_are_sorted_by_path_and_line_without_repeats() {
        let mut problems = Problems::default();
        assert_eq!(problems.result(), Ok(()));
        problems.add("b.toml", 10, "ten");
        problems.add("b.toml", 9, "nine");
        problems.add("b.toml", 9, "nine");
        problems.add("a.toml", 0, "whole file");
        assert_eq!(
            problems.list(),
            ["a.toml: whole file", "b.toml:9: nine", "b.toml:10: ten"]
        );
        assert_eq!(
            problems.result(),
            Err("a.toml: whole file\nb.toml:9: nine\nb.toml:10: ten".to_string())
        );
    }

    #[test]
    fn a_line_is_counted_from_one() {
        let text = "a\nb\n";
        assert_eq!(line_of(text, 0), 1);
        assert_eq!(line_of(text, 1), 1);
        assert_eq!(line_of(text, 2), 2);
        assert_eq!(line_of(text, 4), 3);
        assert_eq!(line_of(text, 99), 3);
    }
}
