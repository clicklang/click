//! Installed Rust frontend selection and extraction, outside the repository.
use std::{fs, path::Path, process::Command};

#[path = "../support/rust_frontend.rs"]
mod examples;
use examples::{cli, project, success};

#[test]
fn missing_installed_rust_frontend_names_the_version_and_install_location() {
    let t = tempfile::tempdir().unwrap();
    let source = t.path().join("project");
    let home = t.path().join("home");
    project(&source);
    let output = cli(
        Path::new(env!("CARGO_BIN_EXE_click")),
        &home,
        &source,
        &["capture"],
    );
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(error.contains(env!("CARGO_PKG_VERSION")), "{error}");
    if cfg!(any(
        all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        ),
        all(target_os = "macos", target_arch = "aarch64")
    )) {
        assert!(
            error.contains("Rust frontend is not installed") && error.contains("frontends/rust"),
            "{error}"
        );
        assert!(error.contains("click add rust"), "{error}");
    } else {
        assert!(error.contains("unavailable"), "{error}");
    }
    assert!(!source.join(".click/captures/manifest.json").exists());
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
#[test]
#[ignore = "requires separately built pinned Charon/compiler; copies the runtime bundle"]
fn installed_rust_frontend_extracts_and_verifies_without_rustup() {
    let t = tempfile::tempdir().unwrap();
    let profile: serde_json::Value =
        serde_json::from_str(include_str!("../../src/languages/rust/charon-profile.json")).unwrap();
    let charon = fs::canonicalize(std::env::var_os("CLICK_CHARON").expect("CLICK_CHARON")).unwrap();
    let sysroot = Command::new("rustup")
        .args([
            "run",
            profile["toolchain"].as_str().unwrap(),
            "rustc",
            "--print",
            "sysroot",
        ])
        .output()
        .unwrap();
    assert!(sysroot.status.success());
    let staged = t.path().join("staged");
    success(
        Command::new("python3")
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("scripts/package-rust-frontend.py"))
            .arg(&staged)
            .arg("--charon-bin")
            .arg(charon.parent().unwrap())
            .arg("--charon-license")
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("target/charon-source/LICENSE.md"))
            .arg("--sysroot")
            .arg(String::from_utf8(sysroot.stdout).unwrap().trim())
            .output()
            .unwrap(),
    );
    let home = t.path().join("moved-home");
    let version = home.join("versions").join(env!("CARGO_PKG_VERSION"));
    fs::create_dir_all(version.join("frontends")).unwrap();
    let bundle = version.join("frontends/rust");
    fs::rename(staged, &bundle).unwrap();
    fs::create_dir_all(version.join("bin")).unwrap();
    let binary = version.join("bin/click");
    fs::copy(env!("CARGO_BIN_EXE_click"), &binary).unwrap();
    let source = t.path().join("project");
    project(&source);
    success(cli(&binary, &home, &source, &["capture"]));
    success(cli(&binary, &home, &source, &["verify", "borrow.click"]));
    let lock = fs::read(source.join(".click/captures/manifest.json")).unwrap();
    success(cli(&binary, &home, &source, &["capture"]));
    assert_eq!(
        fs::read(source.join(".click/captures/manifest.json")).unwrap(),
        lock
    );

    // Different executable bytes with the same pinned runtime handshake must
    // contribute the same release identity. ELF permits trailing build metadata.
    #[cfg(target_os = "linux")]
    for name in ["charon", "charon-driver"] {
        use std::io::Write;
        fs::OpenOptions::new()
            .append(true)
            .open(bundle.join("bin").join(name))
            .unwrap()
            .write_all(b"\nClick test build metadata\n")
            .unwrap();
    }
    success(cli(&binary, &home, &source, &["capture"]));
    assert_eq!(
        fs::read(source.join(".click/captures/manifest.json")).unwrap(),
        lock
    );

    // The existing launch proof also uses the external-crate configuration.
    let adler = t.path().join("adler-proof");
    examples::adler_project(&adler);
    success(cli(&binary, &home, &adler, &["capture"]));
    success(cli(
        &binary,
        &home,
        &adler,
        &["verify", "restoration.click"],
    ));

    // A legacy per-sidecar config is refused with its replacement named.
    let legacy = t.path().join("legacy");
    fs::create_dir_all(&legacy).unwrap();
    fs::write(
        legacy.join("borrow.rs"),
        include_bytes!("../../examples/basic-rust/borrow.rs"),
    )
    .unwrap();
    fs::write(
        legacy.join("borrow.click"),
        include_bytes!("../../examples/basic-rust/borrow.click"),
    )
    .unwrap();
    fs::write(
        legacy.join("borrow.click.import.json"),
        serde_json::json!({
            "schema": 3, "language": "rust", "target": "x86_64-unknown-linux-gnu",
            "source": "borrow.rs", "artifact": "borrow.ullbc"
        })
        .to_string(),
    )
    .unwrap();
    for command in [
        &["capture", "borrow.click"][..],
        &["verify", "borrow.click"],
    ] {
        let refused = cli(&binary, &home, &legacy, command);
        assert!(!refused.status.success());
        let error = String::from_utf8_lossy(&refused.stderr);
        assert!(
            error.contains("per-sidecar import config") && error.contains("click.project.json"),
            "{error}"
        );
    }

    // A compiler-identity mismatch is diagnosed before replacing the lock.
    let manifest_path = bundle.join("frontend.json");
    let original = fs::read(&manifest_path).unwrap();
    let mut manifest: serde_json::Value = serde_json::from_slice(&original).unwrap();
    manifest["compiler_commit"] = "wrong-compiler".into();
    fs::write(&manifest_path, manifest.to_string()).unwrap();
    let failed = cli(&binary, &home, &source, &["capture"]);
    assert!(!failed.status.success());
    let error = String::from_utf8_lossy(&failed.stderr);
    assert!(
        error.contains("Rust frontend version mismatch") && error.contains("wrong-compiler"),
        "{error}"
    );
    assert!(
        error.contains("Remove the Rust frontend") && error.contains("click add rust"),
        "{error}"
    );
    assert_eq!(
        fs::read(source.join(".click/captures/manifest.json")).unwrap(),
        lock
    );
    fs::write(&manifest_path, original).unwrap();

    // Check executable handshakes too, rather than trusting the manifest.
    use std::os::unix::fs::PermissionsExt;
    for (file, expected) in [
        ("bin/charon", "Rust frontend version mismatch"),
        (
            "runtime/bin/rustc",
            "Rust frontend compiler version mismatch",
        ),
        ("bin/charon-driver", "Rust frontend driver version mismatch"),
    ] {
        let path = bundle.join(file);
        let saved = path.with_extension("saved");
        fs::rename(&path, &saved).unwrap();
        fs::write(&path, "#!/bin/sh\necho wrong-version\n").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        let failed = cli(&binary, &home, &source, &["capture"]);
        assert!(!failed.status.success());
        let error = String::from_utf8_lossy(&failed.stderr);
        assert!(error.contains(expected), "{error}");
        assert!(
            error.contains("got ") && error.contains("Remove the Rust frontend"),
            "{error}"
        );
        assert!(error.contains("click add rust"), "{error}");
        assert_eq!(
            fs::read(source.join(".click/captures/manifest.json")).unwrap(),
            lock
        );
        fs::rename(saved, path).unwrap();
    }

    // A partial installation must explain how to replace it: a plain repeat
    // install will correctly refuse the existing incomplete bundle.
    fs::remove_file(&manifest_path).unwrap();
    let missing = cli(&binary, &home, &source, &["capture"]);
    let error = String::from_utf8_lossy(&missing.stderr);
    assert!(!missing.status.success());
    assert!(
        error.contains("Remove the Rust frontend") && error.contains("click add rust"),
        "{error}"
    );

    // Verification needs neither the compiler nor the frontend manifest.
    fs::remove_dir_all(bundle).unwrap();
    success(cli(&binary, &home, &source, &["verify", "borrow.click"]));
}

#[test]
#[ignore = "requires the pinned source-built Charon executable and rustup"]
fn missing_development_toolchain_names_setup_and_override_action() {
    let t = tempfile::tempdir().unwrap();
    project(t.path());
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["capture"])
        .current_dir(t.path())
        .env(
            "CLICK_CHARON",
            std::env::var_os("CLICK_CHARON").expect("CLICK_CHARON"),
        )
        .env("RUSTUP_HOME", t.path().join("empty-rustup"))
        .env("HOME", t.path().join("empty-home"))
        .env("CLICK_HOME", t.path().join("click-home"))
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(
        error.contains("toolchain") && error.contains("CLICK_CHARON"),
        "{error}"
    );
    assert!(
        error.contains("scripts/build-charon.sh --install-toolchain"),
        "{error}"
    );
    assert!(!t.path().join(".click/captures/manifest.json").exists());
}

const PATH_PROJECT: &str = "tests/fixtures/rust-path-dependency";

#[test]
#[ignore = "nightly: multiple compiler-free CLI runs"]
fn cargo_path_dependency_requires_a_matching_interface_and_locked_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, PATH_PROJECT);
    let verify = || {
        cli(
            Path::new(env!("CARGO_BIN_EXE_click")),
            &temp.path().join("home"),
            &root,
            &["verify", "--locked", "app.click"],
        )
    };
    let output = verify();
    assert!(
        String::from_utf8_lossy(&output.stdout).contains("trusts 1 interface file"),
        "{output:?}"
    );
    success(output);
    let refuses = |file: &str, edit: &dyn Fn(&str) -> String, expected: &str| {
        let path = root.join(file);
        let original = fs::read_to_string(&path).unwrap();
        fs::write(&path, edit(&original)).unwrap();
        let out = verify();
        fs::write(path, original).unwrap();
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains(expected),
            "{file}: {error}"
        );
    };
    refuses(
        "app.click",
        &|s| s.lines().skip(1).collect::<Vec<_>>().join("\n"),
        "math::shrink",
    );
    refuses(
        "app.click",
        &|s| format!("{s}\nverify math::shrink;"),
        "math::shrink",
    );
    refuses(
        "math.interface.click",
        &|s| s.replace("x: u32", "x: u64"),
        "signature mismatch",
    );
    refuses(
        "math.interface.click",
        &|s| s.replace("672u32", "673u32"),
        "precondition",
    );
    refuses(
        ".click/captures/manifest.json",
        &|s| {
            let mut lock: serde_json::Value = serde_json::from_str(s).unwrap();
            lock["units"]["app"]["lock"]["sources"]["app/src/lib.rs"]["inputs"]
                .as_object_mut()
                .unwrap()
                .remove("math/src/lib.rs")
                .unwrap();
            lock.to_string()
        },
        "does not match its locked inputs",
    );
    for file in ["app/Cargo.toml", "math/Cargo.toml", "math/src/lib.rs"] {
        refuses(file, &|s| format!("{s}\n"), file);
    }
}

#[test]
#[ignore = "requires separately built pinned Charon/compiler"]
fn cargo_path_dependency_recaptures_in_a_different_directory() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("copy");
    examples::committed_project(&root, PATH_PROJECT);
    let lock = root.join(".click/captures/manifest.json");
    let original = fs::read(&lock).unwrap();
    let capture = || {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .current_dir(&root)
            .args(["capture", "app.click"])
            .output()
            .unwrap()
    };
    success(capture());
    assert_eq!(fs::read(lock).unwrap(), original);
    let manifest = root.join("app/Cargo.toml");
    let contents = fs::read_to_string(&manifest).unwrap();
    for (replacement, expected) in [
        ("{ path = \"../../outside\" }", "inside the Rust unit"),
        ("\"1.0\"", "only direct path dependencies"),
    ] {
        fs::write(
            &manifest,
            contents.replace("{ path = \"../math\" }", replacement),
        )
        .unwrap();
        let out = capture();
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && error.contains(expected), "{error}");
    }
}

/// The caller's file and two interfaces each write out what a `Box<u64>`
/// owns. It is one resource, which the callee takes from the caller.
#[test]
#[ignore = "nightly: capture with pinned Charon"]
fn an_owned_type_crosses_interface_files() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("copy");
    examples::committed_project(&root, PATH_PROJECT);
    let app = |clause: &str| {
        format!(
            "import \"math.interface.click\";\nimport \"second.interface.click\";\n\
             verifying \"app/src/lib.rs\";\n\
             fn app::answer(a: Box<u64>, b: Box<Box<u64>>) -> u64 {{ {clause} ensures result == old(*a); }}\n"
        )
    };
    for (file, contents) in [
        (
            "math/src/lib.rs",
            "pub fn unbox(b: Box<u64>) -> u64 { *b }\npub fn free(b: Box<Box<u64>>) {}\n",
        ),
        (
            "app/src/lib.rs",
            "pub fn answer(a: Box<u64>, b: Box<Box<u64>>) -> u64 { math::free(b); math::unbox(a) }\n",
        ),
        (
            "math.interface.click",
            "fn math::unbox(b: Box<u64>) -> u64 { ensures result == old(*b); }\n",
        ),
        (
            "second.interface.click",
            "fn math::free(b: Box<Box<u64>>) { ensures true; }\n",
        ),
        ("app.click", app("").as_str()),
    ] {
        fs::write(root.join(file), contents).unwrap();
    }
    let click = |command: &str| {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .current_dir(&root)
            .args([command, "app.click"])
            .output()
            .unwrap()
    };
    success(click("capture"));
    success(click("verify"));
    for clause in ["owns Box<u64>(a);", "owns Box<Box<u64>>(b);"] {
        fs::write(root.join("app.click"), app(clause)).unwrap();
        let out = click("verify");
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains("(in app::answer)` unproved"),
            "{clause}: {error}"
        );
    }
}

#[test]
#[ignore = "nightly: capture with pinned Charon and replay the borrowed string scan offline"]
fn borrowed_header_splits_at_the_first_ascii_colon() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, "tests/fixtures/rust-header");
    let click = Path::new(env!("CARGO_BIN_EXE_click"));
    success(
        Command::new(click)
            .current_dir(&root)
            .args(["capture", "headers.click"])
            .output()
            .unwrap(),
    );
    let verify = || {
        cli(
            click,
            &temp.path().join("home"),
            &root,
            &["verify", "--locked", "headers.click"],
        )
    };
    success(verify());

    // The suffix must skip the colon.
    let path = root.join("headers.click");
    let proof = fs::read_to_string(&path).unwrap();
    let invalid = proof.replacen("result.0.len() + 1u64", "result.0.len()", 1);
    assert_ne!(proof, invalid);
    fs::write(path, invalid).unwrap();
    let output = verify();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(error.contains("split_header"), "{error}");
}

const REGISTRY_PROJECT: &str = "tests/fixtures/rust-registry";

#[test]
#[ignore = "nightly: several compiler-free CLI runs"]
fn cargo_registry_replays_without_cargo_or_registry_sources() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, REGISTRY_PROJECT);
    let verify = || {
        cli(
            Path::new(env!("CARGO_BIN_EXE_click")),
            &temp.path().join("home"),
            &root,
            &["verify", "--locked", "search.click"],
        )
    };
    let output = verify();
    assert!(
        String::from_utf8_lossy(&output.stdout).contains("trusts 1 interface file"),
        "{output:?}"
    );
    success(output);
    for (file, expected) in [
        ("Cargo.toml", "Cargo.toml"),
        ("Cargo.lock", "Cargo.lock"),
        ("src/lib.rs", "src/lib.rs"),
        ("search.click", "memchr::memchr"),
    ] {
        let path = root.join(file);
        let original = fs::read_to_string(&path).unwrap();
        let edit = if file == "search.click" {
            original.lines().skip(1).collect::<Vec<_>>().join("\n")
        } else {
            format!("{original}\n")
        };
        fs::write(&path, edit).unwrap();
        let output = verify();
        fs::write(path, original).unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains(expected),
            "{file}: {error}"
        );
    }
}

#[test]
#[ignore = "requires Cargo, cached memchr and the pinned Rust frontend"]
fn cargo_registry_capture_is_relocatable_and_locks_script_outputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, REGISTRY_PROJECT);
    let lock = root.join(".click/captures/manifest.json");
    let original = fs::read_to_string(&lock).unwrap();
    let capture = || {
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(&root)
            .env("CARGO_NET_OFFLINE", "true")
            .args(["click", "capture", "search.click"])
            .output()
            .unwrap()
    };
    success(capture());
    assert_eq!(original, fs::read_to_string(&lock).unwrap());
    fs::write(
        root.join("build.rs"),
        r#"
fn main() {
    std::fs::write("ran","").unwrap();
    println!("cargo:rustc-cfg=generated");
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out.join("needle.rs"),"42").unwrap();
}
"#,
    )
    .unwrap();
    let stale = Command::new(env!("CARGO_BIN_EXE_click"))
        .current_dir(&root)
        .args(["verify", "--locked", "search.click"])
        .output()
        .unwrap();
    assert!(
        !stale.status.success() && String::from_utf8_lossy(&stale.stderr).contains("build.rs"),
        "{stale:?}"
    );
    assert!(!root.join("ran").exists());
    let source = root.join("src/lib.rs");
    let text = fs::read_to_string(&source)
        .unwrap()
        .replace("42", r#"include!(concat!(env!("OUT_DIR"), "/needle.rs"))"#);
    fs::write(source, format!("#[cfg(generated)]\n{text}")).unwrap();
    success(capture());
    fs::remove_file(root.join("ran")).unwrap();
    let verify = || {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .current_dir(&root)
            .args(["verify", "--locked", "search.click"])
            .env("PATH", "")
            .output()
            .unwrap()
    };
    let output = verify();
    assert!(
        String::from_utf8_lossy(&output.stdout).contains("trusts 1 build script"),
        "{output:?}"
    );
    success(output);
    assert!(!root.join("ran").exists());
    fs::write(root.join("build.rs"), "fn main() {}").unwrap();
    assert!(!verify().status.success());
}

const SERDE_PROJECT: &str = "tests/fixtures/rust-serde";

#[test]
fn cargo_derive_replays_offline_and_checks_trust() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, SERDE_PROJECT);
    let verify = || {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .current_dir(&root)
            .args(["verify", "--locked", "read.click"])
            .env("PATH", "")
            .env("CLICK_CHARON", "missing")
            .env("CARGO_HOME", temp.path().join("empty"))
            .output()
            .unwrap()
    };
    let output = verify();
    assert!(
        String::from_utf8_lossy(&output.stdout)
            .contains("trusts 4 build scripts, 1 procedural macro crate"),
        "{output:?}"
    );
    success(output);
    let lock = root.join(".click/captures/manifest.json");
    let original = fs::read_to_string(&lock).unwrap();
    assert!(original.contains("serde_derive@1.0.228"));
    fs::write(
        lock,
        original.replace("serde_derive@1.0.228", "other@1.0.228"),
    )
    .unwrap();
    assert!(!verify().status.success());
}

#[test]
#[ignore = "requires Cargo, cached Serde dependencies and the pinned Rust frontend"]
fn cargo_derive_recaptures_in_a_different_directory() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, SERDE_PROJECT);
    let lock = root.join(".click/captures/manifest.json");
    let original = fs::read_to_string(&lock).unwrap();
    success(
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(&root)
            .env("CARGO_NET_OFFLINE", "true")
            .args(["click", "capture", "read.click"])
            .output()
            .unwrap(),
    );
    assert_eq!(original, fs::read_to_string(lock).unwrap());
}

#[cfg(unix)]
#[test]
#[ignore = "nightly: CLI execution boundary across capture and refresh"]
fn click_never_invokes_cargo_for_manifest_units() {
    use std::os::unix::fs::PermissionsExt;
    let t = tempfile::tempdir().unwrap();
    let root = t.path().join("project");
    examples::committed_project(&root, REGISTRY_PROJECT);
    for tool in ["cargo", "cargo-click"] {
        let p = t.path().join(tool);
        fs::write(&p, "#!/bin/sh\necho ran > \"$MARKER\"\nexit 1\n").unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_click"))
            .current_dir(&root)
            .args(args)
            .env("PATH", t.path())
            .env("MARKER", t.path().join("ran"))
            .env("CLICK_NO_VERSION_DISPATCH", "1")
            .output()
            .unwrap();
        assert!(!t.path().join("ran").exists(), "{args:?}");
        output
    };
    success(run(&["verify", "search.click"]));
    for args in [
        &["capture", "search.click"][..],
        &["capture"],
        &["capture", "src/lib.rs"],
    ] {
        let output = run(args);
        assert!(
            !output.status.success()
                && String::from_utf8_lossy(&output.stderr).contains("cargo click capture"),
            "{output:?}"
        );
    }
    fs::write(root.join("src/lib.rs"), "// changed").unwrap();
    for _ in 0..2 {
        let output = run(&["verify", "search.click"]);
        assert!(
            !output.status.success()
                && String::from_utf8_lossy(&output.stderr).contains("cargo click capture"),
            "{output:?}"
        );
        assert!(
            !run(&["verify", "--locked", "search.click"])
                .status
                .success()
        );
        let _ = fs::remove_file(root.join(".click/captures/manifest.json"));
    }
}

#[test]
#[ignore = "requires Cargo and the pinned Rust frontend"]
fn cargo_feature_selection_controls_capture_and_offline_replay() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"[package]
name = "switches"
version = "0.1.0"
edition = "2024"
[features]
default = ["plain"]
plain = []
alternate = ["extra"]
extra = []
[workspace]
"#,
    )
    .unwrap();
    fs::write(
        root.join("Cargo.lock"),
        "version = 4\n[[package]]\nname = \"switches\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
#[cfg(feature = "plain")]
pub fn value() -> u32 { 1 }
#[cfg(all(not(feature = "plain"), feature = "extra"))]
pub fn value() -> u32 { 2 }
#[cfg(not(any(feature = "plain",feature = "extra")))]
pub fn value() -> u32 { 3 }
"#,
    )
    .unwrap();
    let capture = || {
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(root)
            .env("CARGO_NET_OFFLINE", "true")
            .args(["click", "capture", "value.click"])
            .output()
            .unwrap()
    };
    let verify = || {
        cli(
            Path::new(env!("CARGO_BIN_EXE_click")),
            &root.join("home"),
            root,
            &["verify", "--locked", "value.click"],
        )
    };
    let mut unit =
        serde_json::json!({"language":"rust","manifest":"Cargo.toml","roots":["switches::value"]});
    let write = |unit: &serde_json::Value| {
        fs::write(
            root.join("click.project.json"),
            serde_json::json!({"units":{"app":unit}}).to_string(),
        )
        .unwrap()
    };
    for value in 1..=3 {
        if value > 1 {
            unit["default_features"] = false.into();
            unit["features"] = if value == 2 {
                serde_json::json!(["alternate"])
            } else {
                serde_json::json!([])
            };
        }
        write(&unit);
        if value > 1 {
            assert!(!verify().status.success());
        }
        fs::write(root.join("value.click"),format!("verifying \"src/lib.rs\"; fn switches::value() -> u32 {{ ensures result == {value}; }}")).unwrap();
        success(capture());
        success(verify());
    }
    for features in [
        serde_json::json!(["unknown"]),
        serde_json::json!(["plain", "plain"]),
        serde_json::json!(["plain,extra"]),
    ] {
        unit["features"] = features;
        write(&unit);
        assert!(!capture().status.success());
    }
}

const WORKSPACE_PROJECT: &str = "tests/fixtures/rust-workspace";
#[test]
fn cargo_workspace_replays_only_with_locked_member_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    examples::committed_project(&root, WORKSPACE_PROJECT);
    let verify = || {
        cli(
            Path::new(env!("CARGO_BIN_EXE_click")),
            &temp.path().join("home"),
            &root,
            &["verify", "--locked", "value.click"],
        )
    };
    success(verify());
    for file in [
        "Cargo.toml",
        "Cargo.lock",
        "app/Cargo.toml",
        "math/Cargo.toml",
        "math/src/lib.rs",
        "math/src/value.rs",
    ] {
        let path = root.join(file);
        let text = fs::read_to_string(&path).unwrap();
        fs::write(&path, format!("{text}\n")).unwrap();
        let out = verify();
        assert!(
            !out.status.success() && String::from_utf8_lossy(&out.stderr).contains(file),
            "{file}: {out:?}"
        );
        fs::write(path, text).unwrap();
    }
    fs::write(root.join("math/build.rs"), "fn main() {}").unwrap();
    assert!(!verify().status.success());
    fs::remove_file(root.join("math/build.rs")).unwrap();
    fs::remove_dir_all(root.join("other")).unwrap();
    success(verify());
}

#[test]
#[ignore = "requires Cargo and the pinned Rust frontend"]
fn cargo_workspace_recaptures_one_member_with_shared_lock() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    examples::committed_project(&root, WORKSPACE_PROJECT);
    let lock = root.join(".click/captures/manifest.json");
    let original = fs::read_to_string(&lock).unwrap();
    let capture = || {
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(&root)
            .env("CARGO_NET_OFFLINE", "true")
            .args(["click", "capture", "value.click"])
            .output()
            .unwrap()
    };
    success(capture());
    assert_eq!(original, fs::read_to_string(&lock).unwrap());
    let proof = root.join("value.click");
    let text = fs::read_to_string(&proof).unwrap();
    fs::write(&proof, text.lines().skip(1).collect::<Vec<_>>().join("\n")).unwrap();
    let out = capture();
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("math::answer"),
        "{out:?}"
    );
    assert_eq!(original, fs::read_to_string(lock).unwrap());
}

#[test]
#[ignore = "requires Cargo and the pinned Rust frontend"]
fn cargo_capture_refuses_a_configured_cfg_it_does_not_compile_with() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    for (path, text) in [
        ("Cargo.toml", "[workspace]\nmembers = [\"app\"]\n"),
        (
            "app/Cargo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\
             [lints.rust]\nunexpected_cfgs = \"allow\"\n",
        ),
        (
            "app/src/lib.rs",
            "#[cfg(five)]\npub fn value() -> u32 { 5 }\n\
             #[cfg(not(five))]\npub fn value() -> u32 { 7 }\n",
        ),
        (
            "Cargo.lock",
            "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n",
        ),
        (
            "click.project.json",
            r#"{"units":{"app":{"language":"rust","manifest":"app/Cargo.toml","roots":["app::value"]}}}"#,
        ),
        (
            "value.click",
            "verifying \"app/src/lib.rs\";\nfn app::value() -> u32 { ensures result == 7u32; }\n",
        ),
    ] {
        let path = root.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let capture = || {
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(&root)
            .env("CARGO_NET_OFFLINE", "true")
            .args(["click", "capture", "value.click"])
            .output()
            .unwrap()
    };
    // `cargo build` compiles the body that returns 5 under each of these.
    for (directory, config) in [
        (".", "[build]\nrustflags = [\"--cfg\", \"five\"]\n"),
        ("app", "[target.'cfg(unix)']\nrustflags = \"--cfg=five\"\n"),
    ] {
        let directory = root.join(directory).join(".cargo");
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("config.toml"), config).unwrap();
        let out = capture();
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains("rustflags set `--cfg five`"),
            "{config}: {error}"
        );
        assert!(!root.join(".click/captures/manifest.json").exists());
        fs::remove_dir_all(directory).unwrap();
    }
    // Flags that select no source still capture, as does another target's cfg.
    fs::create_dir_all(root.join(".cargo")).unwrap();
    fs::write(
        root.join(".cargo/config.toml"),
        "[build]\nrustflags = [\"-Dwarnings\", \"-Clink-arg=-s\"]\n\
         [target.wasm32-unknown-unknown]\nrustflags = [\"--cfg\", \"five\"]\n",
    )
    .unwrap();
    success(capture());
    success(cli(
        Path::new(env!("CARGO_BIN_EXE_click")),
        &temp.path().join("home"),
        &root,
        &["verify", "--locked", "value.click"],
    ));
}

const ALIAS_PROJECT: &str = "tests/fixtures/rust-aliases";
#[test]
fn cargo_aliases_replay_with_distinct_contracts() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, ALIAS_PROJECT);
    let verify = || {
        cli(
            Path::new(env!("CARGO_BIN_EXE_click")),
            &temp.path().join("home"),
            &root,
            &["verify", "--locked", "search.click"],
        )
    };
    success(verify());
    let proof = root.join("search.click");
    let original = fs::read_to_string(&proof).unwrap();
    for alias in ["legacy", "modern"] {
        let text = original.replace(&format!("import \"{alias}.interface.click\";"), "");
        fs::write(&proof, text).unwrap();
        let out = verify();
        assert!(
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains(&format!("{alias}::memchr")),
            "{out:?}"
        );
    }
}

#[test]
#[ignore = "requires Cargo, both memchr versions and the pinned Rust frontend"]
fn cargo_aliases_recapture_two_registry_versions() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, ALIAS_PROJECT);
    let lock = root.join(".click/captures/manifest.json");
    let original = fs::read_to_string(&lock).unwrap();
    success(
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(&root)
            .args(["click", "capture", "search.click"])
            .output()
            .unwrap(),
    );
    assert_eq!(original, fs::read_to_string(lock).unwrap());
}

#[test]
#[ignore = "requires Cargo and the pinned Rust frontend"]
fn cargo_refusals_name_only_reached_items_and_derived_methods() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    examples::committed_project(&root, WORKSPACE_PROJECT);
    fs::write(root.join("value.click"), "verifying \"app/src/lib.rs\";").unwrap();
    fs::write(
        root.join("math/src/lib.rs"),
        "pub struct Token(pub u32); impl Token { pub fn val() -> u32 { 42 } } pub fn answer() -> u32 { 42 }",
    )
    .unwrap();
    let capture = |source: &str| {
        fs::write(root.join("app/src/lib.rs"), source).unwrap();
        Command::new(env!("CARGO_BIN_EXE_cargo-click"))
            .current_dir(&root)
            .env("CARGO_NET_OFFLINE", "true")
            .args(["click", "capture", "value.click"])
            .output()
            .unwrap()
    };
    success(capture(
        "pub fn value()->u32{42} pub fn unused(x:&math::Token)->u32{math::answer()+x.0}",
    ));
    let refusal = |source: &str| {
        let out = capture(source);
        assert!(!out.status.success(), "{out:?}");
        String::from_utf8(out.stderr).unwrap()
    };
    let error = refusal("pub fn value()->u32{math::answer()}");
    assert!(
        error.contains("math::answer") && error.contains(".interface.click"),
        "{error}"
    );
    let error = refusal("pub fn value()->u32{math::Token::val()}");
    assert!(error.contains("math::Token::val"), "{error}");
    let error = refusal("pub fn value(x:&math::Token)->u32{x.0}");
    assert!(error.contains("dependency type `math::Token`"), "{error}");
    let error =
        refusal("#[derive(PartialEq)] pub struct A(u32); pub fn value()->bool{A(42)==A(1)}");
    assert!(
        error.contains("derived `PartialEq::eq`") && error.contains("trait method"),
        "{error}"
    );
    let error = refusal(
        "pub struct A(u32); impl PartialEq for A {fn eq(&self,r:&Self)->bool{self.0==r.0}} pub fn value()->bool{A(42)==A(1)}",
    );
    assert!(
        error.contains("trait method") && !error.contains("derived"),
        "{error}"
    );
}

#[test]
#[ignore = "requires Cargo, cached Serde dependencies and the pinned Rust frontend"]
fn cargo_derive_refusal_identifies_generated_helper() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    examples::committed_project(&root, SERDE_PROJECT);
    fs::write(
        root.join("src/lib.rs"),
        r#"#[derive(serde::Deserialize)]
pub struct Reading { pub value: u32 }
pub fn read() -> u32 {
    let d = serde::de::value::U32Deserializer::<serde::de::value::Error>::new(0);
    serde::Deserialize::deserialize(d).map(|r: Reading| r.value).unwrap_or(0)
}"#,
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_cargo-click"))
        .current_dir(&root)
        .env("CARGO_NET_OFFLINE", "true")
        .args(["click", "capture", "read.click"])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success()
            && error.contains("src/lib.rs:1")
            && error.contains("derived `Deserialize::deserialize`")
            && error.contains("enum in a crate unit"),
        "{error}"
    );
}
