//! Repository tasks for krino, run from the repository root as
//! `cargo xtask <command>`.

mod check;
mod commits;
mod corpus;
mod deps;
mod docs;
mod engine;
#[cfg(test)]
mod mutation_probe;
mod pins;
mod problems;
mod receipt;
mod repo;
#[cfg(test)]
mod scratch;
mod source;
mod toolchain;
mod upstream_tests;
mod workflows;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// A command of `cargo xtask`.
struct Command {
    name: &'static str,
    about: &'static str,
}

/// Every command that `cargo xtask` provides.
const COMMANDS: &[Command] = &[
    Command {
        name: "check",
        about: "Run the dependency, Lean version, format, Clippy, test, documentation, commit message and workflow checks, and Lean on the files of corpus/core; with --receipt <path>, also write a JSON receipt of the run",
    },
    Command {
        name: "engine-build",
        about: "Build Lean from source with the patches of the port, compare it with the release package, and write a JSON report to <path>",
    },
    Command {
        name: "upstream-tests",
        about: "Run the elaboration tests of Lean with the release package, and write a JSON report to <path>",
    },
    Command {
        name: "help",
        about: "List the commands",
    },
];

fn print_help() {
    println!("Usage: cargo xtask <command>\n\nCommands:");
    for command in COMMANDS {
        println!("  {:<14} {}", command.name, command.about);
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["check"] => check::run(repo::root(), None),
        ["check", "--receipt", path] => check::run(repo::root(), Some(PathBuf::from(path))),
        ["engine-build", path] => engine::run(&repo::root(), Path::new(path)),
        ["upstream-tests", path] => upstream_tests::run(&repo::root(), Path::new(path)),
        [] | ["help"] => {
            print_help();
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("unknown command: cargo xtask {}\n", args.join(" "));
            print_help();
            ExitCode::from(2)
        }
    }
}
