//! Explicit Cargo build entry point. Click itself must never dispatch here.
use std::{env, path::Path, process::ExitCode};

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let command = args.next();
    let command = if command.as_deref() == Some("click".as_ref()) {
        args.next()
    } else {
        command
    };
    match (
        command.as_deref().and_then(|s| s.to_str()),
        args.next(),
        args.next(),
    ) {
        (Some("capture"), Some(file), None) => {
            match click::cli::cargo_capture_sidecar(Path::new(&file)) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("cargo click: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        (Some("--version" | "-V"), None, None) => {
            println!("cargo-click {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!(
                "Usage: cargo click capture <sidecar.click>\nOnly use this build command in trusted projects. It may execute project code."
            );
            if matches!(
                command.as_deref().and_then(|s| s.to_str()),
                Some("--help" | "-h")
            ) {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(2)
            }
        }
    }
}
