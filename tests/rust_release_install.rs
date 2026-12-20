//! Dedicated release packaging check; intentionally outside the normal gate.
#![cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]

#[path = "support/rust_frontend.rs"]
mod examples;
#[path = "support/release_assets.rs"]
mod release_assets;

#[test]
#[ignore = "release packaging: requires CLICK_RUST_FRONTEND_ARCHIVE from a release Charon build"]
fn rust_release_archive_installs_and_verifies() {
    use examples::{cli, success};
    use std::{fs, path::PathBuf, process::Command};
    let archive = fs::canonicalize(PathBuf::from(std::env::var_os("CLICK_RUST_FRONTEND_ARCHIVE")
        .expect("set CLICK_RUST_FRONTEND_ARCHIVE to the release archive; no development-bundle fallback"))).unwrap();
    let name = if cfg!(target_os = "macos") {
        "click-rust-frontend-aarch64-apple-darwin.tar.gz"
    } else {
        "click-rust-frontend-x86_64-unknown-linux-gnu.tar.gz"
    };
    assert_eq!(archive.file_name().unwrap(), name);
    let checksum = archive.with_file_name(format!("{name}.sha256"));
    assert!(
        checksum.is_file(),
        "the checksum must come from the release packaging step"
    );
    let t = tempfile::tempdir().unwrap();
    let assets = t.path().join("assets");
    fs::create_dir(&assets).unwrap();
    fs::hard_link(&archive, assets.join(name))
        .or_else(|_| fs::copy(&archive, assets.join(name)).map(|_| ()))
        .unwrap();
    fs::copy(checksum, assets.join(format!("{name}.sha256"))).unwrap();
    let transport = release_assets::curl_transport(t.path());
    let requests = t.path().join("requests.txt");
    let home = t.path().join("fresh-home");
    fs::create_dir_all(home.join("bin")).unwrap();
    let launcher = home.join("bin/click");
    fs::copy(env!("CARGO_BIN_EXE_click"), &launcher).unwrap();
    let version = env!("CARGO_PKG_VERSION");
    assert!(!home.join("versions").exists());
    // The installer adds the launcher's own version, then `click add rust`
    // downloads the front end.
    success(
        Command::new(&launcher)
            .args(["version", "add", version])
            .current_dir(t.path())
            .env("CLICK_HOME", &home)
            .env("HOME", home.join("empty-home"))
            .env("PATH", &transport)
            .env("CLICK_RELEASE_REPOSITORY", "clicklang/click")
            .env("FIXTURE_ASSETS", &assets)
            .env("FIXTURE_REQUESTS", &requests)
            .env_remove("CLICK_CHARON")
            .env_remove("RUSTUP_HOME")
            .env_remove("CARGO_HOME")
            .output()
            .unwrap(),
    );
    success(
        Command::new(&launcher)
            .args(["add", "rust"])
            .current_dir(t.path())
            .env("CLICK_HOME", &home)
            .env("HOME", home.join("empty-home"))
            .env("PATH", &transport)
            .env("CLICK_RELEASE_REPOSITORY", "clicklang/click")
            .env("FIXTURE_ASSETS", &assets)
            .env("FIXTURE_REQUESTS", &requests)
            .env_remove("CLICK_CHARON")
            .env_remove("RUSTUP_HOME")
            .env_remove("CARGO_HOME")
            .output()
            .unwrap(),
    );
    let expected = format!(
        "https://github.com/clicklang/click/releases/download/v{version}/{name}\nhttps://github.com/clicklang/click/releases/download/v{version}/{name}.sha256\n"
    );
    assert_eq!(fs::read_to_string(&requests).unwrap(), expected);

    // Relocate the installed version, then remove even the fixture transport.
    let relocated = t.path().join("relocated-home");
    fs::rename(&home, &relocated).unwrap();
    fs::remove_dir_all(assets).unwrap();
    fs::remove_dir_all(transport).unwrap();
    let installed = relocated.join("versions").join(version);
    let binary = installed.join("bin/click");
    let profile: serde_json::Value =
        serde_json::from_str(include_str!("../src/languages/rust/charon-profile.json")).unwrap();
    let listed = cli(&binary, &relocated, t.path(), &["version", "list"]);
    assert!(listed.status.success());
    assert!(String::from_utf8_lossy(&listed.stdout).contains(&format!(
        "Rust frontend: Charon {}",
        profile["extractor_version"].as_str().unwrap()
    )));
    success(cli(&binary, &relocated, t.path(), &["add", "rust"]));

    let helper = Command::new(relocated.join("bin/cargo-click"))
        .arg("--version")
        .env("PATH", "")
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&helper.stdout).trim(),
        format!("cargo-click {version}")
    );
    success(helper);

    let basic = t.path().join("basic");
    examples::committed_project(&basic, "examples/basic-rust");
    success(cli(&binary, &relocated, &basic, &["capture"]));
    success(cli(
        &binary,
        &relocated,
        &basic,
        &["verify", "borrow.click"],
    ));
    let lock = fs::read(basic.join(".click/captures/manifest.json")).unwrap();
    assert_eq!(
        lock,
        include_bytes!("../examples/basic-rust/.click/captures/manifest.json")
    );
    success(cli(&binary, &relocated, &basic, &["capture"]));
    assert_eq!(
        fs::read(basic.join(".click/captures/manifest.json")).unwrap(),
        lock
    );
    assert_eq!(
        fs::read(basic.join("borrow.rs")).unwrap(),
        include_bytes!("../examples/basic-rust/borrow.rs")
    );
    // Verification uses the committed lock offline, with the frontend removed.
    fs::remove_dir_all(installed.join("frontends/rust")).unwrap();
    success(cli(
        &binary,
        &relocated,
        &basic,
        &["verify", "borrow.click"],
    ));
}
