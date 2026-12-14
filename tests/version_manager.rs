use std::{fs, process::Command};

#[test]
fn version_manager_help_succeeds_without_installation_or_project_changes() {
    let directory = tempfile::tempdir().unwrap();
    let home = directory.path().join("uncreated-home");
    let pin = directory.path().join(".click-version");
    // Help must work even when reading the selected version would fail.
    fs::write(&pin, "invalid/version\n").unwrap();
    for command in [
        &["upgrade"][..],
        &["add"],
        &["remove"],
        &["languages"],
        &["version"],
        &["version", "add"],
        &["version", "use"],
        &["version", "default"],
        &["version", "list"],
        &["version", "remove"],
    ] {
        let command = command.join(" ");
        for flag in ["--help", "-h"] {
            let output = Command::new(env!("CARGO_BIN_EXE_click"))
                .args(command.split(' ').chain([flag]))
                .current_dir(directory.path())
                .env("CLICK_HOME", &home)
                // Any attempted download would fail, even on a networked host.
                .env("PATH", "")
                .env("CLICK_RELEASE_REPOSITORY", "invalid repository")
                .output()
                .unwrap();
            assert!(output.status.success(), "{command} {flag}: {output:?}");
            assert!(output.stderr.is_empty(), "{command} {flag}: {output:?}");
            assert_eq!(
                String::from_utf8(output.stdout).unwrap(),
                "version-manager commands:\n  click upgrade\n  click add <cpp|rust>\n  click remove <cpp|rust>\n  click languages\n  click version add <VERSION|latest>\n  click version use [VERSION|--unset]\n  click version default [VERSION]\n  click version list\n  click version remove <VERSION>\n",
                "{command} {flag}"
            );
            assert!(!home.exists(), "{command} {flag} created CLICK_HOME");
            assert_eq!(fs::read_to_string(&pin).unwrap(), "invalid/version\n");
        }
    }
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
#[test]
fn rust_frontend_install_checks_the_archive_and_installs_beside_its_click_version() {
    use flate2::{Compression, write::GzEncoder};
    use sha2::{Digest, Sha256};
    use std::{io::Write, os::unix::fs::PermissionsExt};
    let t = tempfile::tempdir().unwrap();
    let version = env!("CARGO_PKG_VERSION");
    let (host, wrong_host) = if cfg!(target_os = "macos") {
        ("aarch64-apple-darwin", "x86_64-unknown-linux-gnu")
    } else {
        ("x86_64-unknown-linux-gnu", "aarch64-apple-darwin")
    };
    let staged = t.path().join("staged");
    for name in [
        "bin/charon",
        "bin/charon-driver",
        "runtime/bin/rustc",
        "bin/cargo-click",
    ] {
        fs::create_dir_all(staged.join(name).parent().unwrap()).unwrap();
        fs::write(staged.join(name), b"frontend fixture").unwrap();
    }
    fs::create_dir_all(staged.join("runtime/lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    fs::write(
        staged.join("frontend.json"),
        serde_json::json!({
            "schema": 1, "click_version": version, "host": host,
        "extractor_version": "fixture-version", "extractor_revision": "fixture-revision", "compiler_commit": "fixture-compiler",
            "charon": "bin/charon", "driver": "bin/charon-driver",
            "rustc": "runtime/bin/rustc", "sysroot": "runtime"
        })
        .to_string(),
    )
    .unwrap();
    let encoder = GzEncoder::new(Vec::new(), Compression::fast());
    let mut tar = tar::Builder::new(encoder);
    tar.append_dir_all("rust", &staged).unwrap();
    let archive = tar.into_inner().unwrap().finish().unwrap();
    let assets = t.path().join("assets");
    fs::create_dir(&assets).unwrap();
    let name = &format!("click-rust-frontend-{host}.tar.gz");
    fs::write(assets.join(name), &archive).unwrap();
    let checksum = format!("{:x}  {name}\n", Sha256::digest(&archive));
    fs::write(assets.join(format!("{name}.sha256")), &checksum).unwrap();
    let bin = t.path().join("tools");
    fs::create_dir(&bin).unwrap();
    let mut curl = fs::File::create(bin.join("curl")).unwrap();
    // The fixture transport supplies exactly the release assets. Downloads
    // still pass through the real checksum and archive installation code.
    curl.write_all(b"#!/bin/sh\nwhile [ \"$1\" != --output ]; do shift; done\nshift\noutput=$1\nshift\n/bin/cp \"$FIXTURE_ASSETS/${1##*/}\" \"$output\"\n").unwrap();
    drop(curl);
    fs::set_permissions(bin.join("curl"), fs::Permissions::from_mode(0o755)).unwrap();
    let home = t.path().join("home");
    let installed = home.join("versions").join(version);
    fs::create_dir_all(installed.join("bin")).unwrap();
    fs::copy(env!("CARGO_BIN_EXE_click"), installed.join("bin/click")).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .args(args)
            .current_dir(t.path())
            .env("CLICK_HOME", &home)
            .env("PATH", &bin)
            .env("FIXTURE_ASSETS", &assets)
            .output()
            .unwrap()
    };
    let result = run(&["add", "rust"]);
    assert!(result.status.success(), "{result:?}");
    assert!(installed.join("frontends/rust/runtime/bin/rustc").is_file());
    assert_eq!(
        fs::read(home.join("bin/cargo-click")).unwrap(),
        b"frontend fixture"
    );
    assert!(
        String::from_utf8_lossy(&run(&["version", "list"]).stdout)
            .contains("Rust frontend: Charon fixture-version")
    );
    // Repeated installs use the existing bundle without downloading it again.
    fs::remove_file(assets.join(name)).unwrap();
    assert!(run(&["add", "rust"]).status.success());
    let manifest = installed.join("frontends/rust/frontend.json");
    let mut fields: serde_json::Value =
        serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
    fields["host"] = wrong_host.into();
    fs::write(&manifest, fields.to_string()).unwrap();
    let wrong = run(&["add", "rust"]);
    assert!(!wrong.status.success());
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("does not match Click"));
    fs::remove_dir_all(installed.join("frontends")).unwrap();
    fs::write(assets.join(name), archive).unwrap();
    fs::write(assets.join(format!("{name}.sha256")), "0".repeat(64)).unwrap();
    let failed = run(&["add", "rust"]);
    assert!(!failed.status.success());
    assert!(
        String::from_utf8_lossy(&failed.stderr).contains("SHA-256 mismatch"),
        "{failed:?}"
    );
    assert!(!installed.join("frontends/rust").exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn cpp_frontend_install_checks_the_bundle_against_the_pinned_profile() {
    use flate2::{Compression, write::GzEncoder};
    use sha2::{Digest, Sha256};
    use std::{io::Write, os::unix::fs::PermissionsExt};
    let t = tempfile::tempdir().unwrap();
    let version = env!("CARGO_PKG_VERSION");
    let profile: serde_json::Value =
        serde_json::from_str(include_str!("../src/languages/cpp/frontend-profile.json")).unwrap();
    let archive_for = |click_version: &str, clang_version: &serde_json::Value| {
        let staged = t.path().join("staged");
        let _ = fs::remove_dir_all(&staged);
        fs::create_dir_all(staged.join("clang-resource/include")).unwrap();
        fs::write(staged.join("click-cpp-exporter"), b"exporter fixture").unwrap();
        fs::write(staged.join("clang-resource/include/stddef.h"), b"").unwrap();
        fs::write(
            staged.join("frontend.json"),
            serde_json::json!({
                "schema": 1, "click_version": click_version, "host": "x86_64-unknown-linux-gnu",
                "exporter_version": profile["exporter_version"], "clang_version": clang_version,
                "artifact_schema": profile["artifact_schema"],
                "exporter": "click-cpp-exporter", "resource_dir": "clang-resource"
            })
            .to_string(),
        )
        .unwrap();
        let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
        tar.append_dir_all("cpp", &staged).unwrap();
        tar.into_inner().unwrap().finish().unwrap()
    };
    let archive = |clang_version: &serde_json::Value| archive_for(version, clang_version);
    let assets = t.path().join("assets");
    fs::create_dir(&assets).unwrap();
    let name = "click-cpp-frontend-x86_64-unknown-linux-gnu.tar.gz";
    let publish = |archive: &[u8]| {
        fs::write(assets.join(name), archive).unwrap();
        let checksum = format!("{:x}  {name}\n", Sha256::digest(archive));
        fs::write(assets.join(format!("{name}.sha256")), checksum).unwrap();
    };
    let bin = t.path().join("tools");
    fs::create_dir(&bin).unwrap();
    let mut curl = fs::File::create(bin.join("curl")).unwrap();
    curl.write_all(b"#!/bin/sh\nwhile [ \"$1\" != --output ]; do shift; done\nshift\noutput=$1\nshift\n/bin/cp \"$FIXTURE_ASSETS/${1##*/}\" \"$output\"\n").unwrap();
    drop(curl);
    fs::set_permissions(bin.join("curl"), fs::Permissions::from_mode(0o755)).unwrap();
    let home = t.path().join("home");
    let installed = home.join("versions").join(version);
    fs::create_dir_all(installed.join("bin")).unwrap();
    fs::copy(env!("CARGO_BIN_EXE_click"), installed.join("bin/click")).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .args(args)
            .current_dir(t.path())
            .env("CLICK_HOME", &home)
            .env("PATH", &bin)
            .env("FIXTURE_ASSETS", &assets)
            .output()
            .unwrap()
    };
    // A bundle built against another Clang is refused and not installed.
    publish(&archive(&serde_json::json!("0.0.0")));
    let failed = run(&["add", "cpp"]);
    assert!(!failed.status.success());
    assert!(
        String::from_utf8_lossy(&failed.stderr)
            .contains("C++ frontend bundle is incomplete or does not match"),
        "{failed:?}"
    );
    assert!(!installed.join("frontends/cpp").exists());
    publish(&archive(&profile["clang_version"]));
    let result = run(&["add", "cpp"]);
    assert!(result.status.success(), "{result:?}");
    // The layout the C++ runtime resolves.
    assert!(installed.join("frontends/cpp/click-cpp-exporter").is_file());
    assert!(
        installed
            .join("frontends/cpp/clang-resource/include/stddef.h")
            .is_file()
    );
    assert!(
        String::from_utf8_lossy(&run(&["version", "list"]).stdout).contains(&format!(
            "C++ frontend: exporter {} (Clang {})",
            profile["exporter_version"].as_str().unwrap(),
            profile["clang_version"].as_str().unwrap()
        ))
    );
    assert!(!run(&["add", "cpp", "cpp"]).status.success());
    let languages = String::from_utf8(run(&["languages"]).stdout).unwrap();
    assert!(languages.contains("  c     built in"), "{languages}");
    assert!(languages.contains("  c++   installed"), "{languages}");
    assert!(
        languages.contains("  rust  not installed; run `click add rust`"),
        "{languages}"
    );

    // A newly added version receives the languages the current one has.
    let other = "9.9.9";
    let release = t.path().join("release");
    fs::create_dir_all(&release).unwrap();
    fs::write(release.join("click"), b"fixture click").unwrap();
    let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
    tar.append_dir_all("clicklang", &release).unwrap();
    let click_archive = tar.into_inner().unwrap().finish().unwrap();
    let click_name = "clicklang-x86_64-unknown-linux-gnu.tar.gz";
    fs::write(assets.join(click_name), &click_archive).unwrap();
    fs::write(
        assets.join(format!("{click_name}.sha256")),
        format!("{:x}  {click_name}\n", Sha256::digest(&click_archive)),
    )
    .unwrap();
    publish(&archive_for(other, &profile["clang_version"]));
    let added = run(&["version", "add", other]);
    assert!(added.status.success(), "{added:?}");
    let carried = home.join("versions").join(other).join("frontends/cpp");
    assert!(carried.join("click-cpp-exporter").is_file());
    assert!(
        !home
            .join("versions")
            .join(other)
            .join("frontends/rust")
            .exists()
    );
    // `click remove` removes the current version's front end only.
    let removed = run(&["remove", "c++"]);
    assert!(removed.status.success(), "{removed:?}");
    assert!(!installed.join("frontends/cpp").exists());
    assert!(carried.join("click-cpp-exporter").is_file());
    let refused = run(&["add", "c"]);
    assert!(String::from_utf8_lossy(&refused.stderr).contains("C is built into Click"));
}

/// `click version remove` deletes an installed version, but not the one the
/// global default or the project's pin selects; the old top-level names are
/// gone.
#[test]
fn version_remove_refuses_the_selected_version() {
    let t = tempfile::tempdir().unwrap();
    let home = t.path().join("home");
    for version in ["0.0.1", "0.0.2"] {
        let bin = home.join("versions").join(version).join("bin");
        fs::create_dir_all(&bin).unwrap();
        fs::write(bin.join("click"), b"").unwrap();
    }
    let project = t.path().join("project");
    fs::create_dir_all(&project).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_click"))
            .args(args)
            .current_dir(&project)
            .env("CLICK_HOME", &home)
            .env("PATH", "")
            .output()
            .unwrap()
    };
    assert!(run(&["version", "default", "0.0.1"]).status.success());
    assert!(run(&["version", "use", "0.0.2"]).status.success());
    let refused = run(&["version", "remove", "0.0.1"]);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("global default"));
    let refused = run(&["version", "remove", "0.0.2"]);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("pins Click 0.0.2"));
    assert!(run(&["version", "use", "--unset"]).status.success());
    let removed = run(&["version", "remove", "0.0.2"]);
    assert!(removed.status.success(), "{removed:?}");
    assert!(!home.join("versions/0.0.2").exists());
    let listed = String::from_utf8(run(&["version", "list"]).stdout).unwrap();
    assert_eq!(listed, "0.0.1 (default)\n");
    for old in ["install", "use", "default", "versions"] {
        let output = run(&[old]);
        assert!(!output.status.success(), "{old}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("unknown command"));
    }
}

#[cfg(unix)]
#[test]
fn project_execution_boundary_for_tool_selection() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let home = root.join("install");
    let marker = root.join("ran");
    let tool = root.join("tool");
    fs::write(&tool, "#!/bin/sh\necho ran > ran\nexit 1\n").unwrap();
    fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).unwrap();
    symlink(&tool, root.join("curl")).unwrap();
    let run = |args: &[&str], key: &str, value: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_click"))
            .current_dir(root)
            .args(args)
            .env("CLICK_HOME", &home)
            .env("PATH", ".")
            .env(key, value)
            .output()
            .unwrap();
        assert!(
            !marker.exists() && !out.status.success(),
            "{args:?} {out:?}"
        );
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let error = run(&["version", "add", "1.2.3"], "CLICK_HOME", "install");
    assert!(error.contains("absolute"), "{error}");
    let error = run(&["version", "add", "1.2.3"], "PATH", ".");
    assert!(error.contains("absolute PATH"), "{error}");

    for (language, name, key) in [
        ("rust", "lib.rs", "CLICK_CHARON"),
        ("c++", "lib.cpp", "CLICK_CPP_EXPORTER"),
    ] {
        fs::write(root.join(name), "").unwrap();
        let source = if language == "c++" {
            serde_json::json!({"functions":["value"]})
        } else {
            serde_json::json!({})
        };
        fs::write(
            root.join("click.project.json"),
            serde_json::json!({"units":{"app":{"language":language,"sources":{(name):source}}}})
                .to_string(),
        )
        .unwrap();
        let error = run(&["capture"], key, "tool");
        assert!(error.contains("absolute"), "{language} {error}");
    }
    // Validate both levels of C++ arguments before even querying tool identity.
    for (unit_args, source_args) in [
        (vec!["-include", "@options"], vec![]),
        (vec![], vec!["--sysroot", "-other"]),
    ] {
        let project = serde_json::json!({"units":{"app":{"language":"c++","args":unit_args,"sources":{"lib.cpp":{"functions":["value"],"args":source_args}}}}});
        fs::write(root.join("click.project.json"), project.to_string()).unwrap();
        let error = run(&["capture"], "CLICK_CPP_EXPORTER", tool.to_str().unwrap());
        assert!(error.contains("operand"), "{error}");
    }
    // Use a relocated launcher so the development-binary dispatch exemption
    // does not hide version selection.
    let launcher = root.join("launcher");
    fs::copy(env!("CARGO_BIN_EXE_click"), &launcher).unwrap();
    let bin = home.join("versions/1.2.3/bin");
    fs::create_dir_all(&bin).unwrap();
    symlink(&tool, bin.join("click")).unwrap();
    fs::write(root.join(".click-version"), "1.2.3").unwrap();
    let output = Command::new(launcher)
        .arg("--help")
        .current_dir(root)
        .env("CLICK_HOME", &home)
        .env_remove("CLICK_NO_VERSION_DISPATCH")
        .output()
        .unwrap();
    assert!(
        !marker.exists()
            && !output.status.success()
            && String::from_utf8_lossy(&output.stderr).contains("dispatch"),
        "{output:?}"
    );
}
