use sha2::Digest;
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

/// A project unit whose root is an external tree beside the project,
/// locked by hand as the offline fixture is: its files are rechecked
/// relative to the unit root, and the sidecar names the source by its own
/// relative path.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn project_unit_loads_an_external_root_offline() {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = fs::canonicalize(std::env::temp_dir())
        .unwrap()
        .join(format!(
            "click-c-unit-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    let upstream = root.join("upstream");
    let proofs = root.join("proofs");
    fs::create_dir_all(&upstream).unwrap();
    fs::create_dir_all(proofs.join("checks")).unwrap();
    fs::create_dir_all(proofs.join(".click/captures/up")).unwrap();
    let source = b"#include \"local.h\"\nint answer(void) { return VALUE; }\n";
    let header = b"#define VALUE 42\n";
    let artifact = b"int answer(void) { return 42; }\n";
    fs::write(upstream.join("main.c"), source).unwrap();
    fs::write(upstream.join("local.h"), header).unwrap();
    fs::write(proofs.join(".click/captures/up/main.c.i"), artifact).unwrap();
    let sidecar = proofs.join("checks/main.click");
    let proof = "target \"x86_64-unknown-linux-gnu\"; mode \"kernel\"; verifying \"../../upstream/main.c\"; int answer() { ensures result == 42; }";
    fs::write(&sidecar, proof).unwrap();
    let describe = |args: &[&str]| {
        serde_json::json!({
            "target": "x86_64-unknown-linux-gnu",
            "mode": "kernel",
            "units": {"up": {
                "language": "c",
                "root": "../upstream",
                "compiler": "/usr/bin/gcc",
                "args": args,
                "sources": {"main.c": {}}
            }}
        })
        .to_string()
    };
    let project_file = proofs.join(crate::project::FILE_NAME);
    fs::write(&project_file, describe(&[])).unwrap();
    let legacy = crate::languages::c::compiler_import::external_unit_lock(
        &proofs, &upstream, header, source, artifact,
    );

    let load = || match crate::inputs::read_verification_inputs(&sidecar, proof)? {
        crate::inputs::VerificationInput::Prepared(imports) => Ok(imports),
        _ => Err("expected the unit's prepared source".to_string()),
    };
    let imports = load().unwrap();
    assert_eq!(imports[0].logical_source(), "../../upstream/main.c");
    assert_eq!(imports[0].source(), "int answer(void) { return 42; }\n");
    crate::surface::verify_c_prepared_sources(proof, &imports).unwrap();

    fs::write(upstream.join("local.h"), "#define VALUE 43\n").unwrap();
    let error = load().unwrap_err();
    assert!(
        error.contains("local.h") && error.contains("differs from its import lock"),
        "{error}"
    );
    fs::write(upstream.join("local.h"), header).unwrap();
    load().unwrap();

    // A changed source or artifact cannot reuse the lock.
    for (path, original, replacement) in [
        (
            upstream.join("main.c"),
            &source[..],
            &b"int answer(void) { return 43; }\n"[..],
        ),
        (
            proofs.join(".click/captures/up/main.c.i"),
            &artifact[..],
            &b"int answer(void) { return 43; }\n"[..],
        ),
    ] {
        fs::write(&path, replacement).unwrap();
        assert!(load().is_err(), "{}", path.display());
        fs::write(&path, original).unwrap();
    }
    load().unwrap();

    // Neither can a lock whose recorded toolchain, unit dependencies or
    // option profile differ from what was prepared.
    let lock_file = proofs.join(crate::project::LOCK_NAME);
    let original_lock = fs::read(&lock_file).unwrap();
    for field in ["toolchain", "unit_dependencies", "option_profile"] {
        let mut altered: serde_json::Value = serde_json::from_slice(&original_lock).unwrap();
        let entry = &mut altered["units"]["up"]["lock"];
        match field {
            "toolchain" => {
                entry["c"]["toolchain"]["driver_sha256"] =
                    serde_json::json!(format!("{:x}", sha2::Sha256::digest(b"other")))
            }
            "option_profile" => {
                entry["c"]["option_profile"] = serde_json::json!("linux-6.8-x86_64-kbuild")
            }
            _ => entry["c"]["sources"][0]["unit_dependencies"] = serde_json::json!({}),
        }
        fs::write(&lock_file, serde_json::to_vec(&altered).unwrap()).unwrap();
        let error = load().expect_err(field);
        if field == "option_profile" {
            assert!(error.contains("option profile does not match"), "{error}");
        }
    }
    // An entry in the shape before the shared envelope is refused with
    // the command that prepares it again.
    let mut altered: serde_json::Value = serde_json::from_slice(&original_lock).unwrap();
    altered["units"]["up"]["lock"] = legacy;
    fs::write(&lock_file, serde_json::to_vec(&altered).unwrap()).unwrap();
    let error = load().unwrap_err();
    assert!(
        error.contains("is in an earlier format; run `click capture`"),
        "{error}"
    );
    fs::write(&lock_file, original_lock).unwrap();
    load().unwrap();

    fs::write(&project_file, describe(&["-DVALUE=42"])).unwrap();
    let error = load().unwrap_err();
    assert!(error.contains("does not match its description"), "{error}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn linux_gcc_import_verifies_offline_after_relocation() {
    struct CopiedFixture(PathBuf);
    impl Drop for CopiedFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let original = crate::workspace_root().join("tests/fixtures/cross-host-c-import");
    let root = fs::canonicalize(std::env::temp_dir())
        .unwrap()
        .join(format!(
            "click-c-real-offline-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    fs::create_dir(&root).unwrap();
    let fixture = CopiedFixture(root);
    for name in [
        "main.c",
        "bits.h",
        "local.h",
        "main.click",
        crate::project::FILE_NAME,
        crate::project::LOCK_NAME,
        ".click/captures/main/main.c.i",
    ] {
        let destination = fixture.0.join(name);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::copy(original.join(name), destination).unwrap();
    }
    crate::languages::c::compiler_import::check_relocated_lock(&fixture.0);
    let sidecar = fixture.0.join("main.click");
    let proof = fs::read_to_string(&sidecar).unwrap();
    let crate::inputs::VerificationInput::Prepared(imports) =
        crate::inputs::read_verification_inputs(&sidecar, &proof).unwrap()
    else {
        panic!("ordinary loading must select the locked GCC artifact");
    };
    let original_sidecar = original.join("main.click");
    let crate::inputs::VerificationInput::Prepared(original_imports) =
        crate::inputs::read_verification_inputs(&original_sidecar, &proof).unwrap()
    else {
        panic!("the committed fixture must select its locked GCC artifact");
    };
    assert_eq!(imports[0].identity(), original_imports[0].identity());
    assert!(imports[0].source().contains("return 8"));
    assert!(imports[0].source().contains("+ 34;"));
    let verified = crate::surface::verify_c_prepared_sources(&proof, &imports).unwrap();
    assert_eq!(
        verified[0].import_identity.as_deref(),
        Some(imports[0].identity())
    );
    let offset = proof.find("ensures").unwrap();
    let line = proof[..offset]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count()
        + 1;
    let column = offset - proof[..offset].rfind('\n').unwrap();
    let expanded =
        crate::surface::expand_c_prepared_tactic_source_at(&proof, &imports, line, column).unwrap();
    assert_ne!(expanded, proof);
    crate::surface::verify_c_prepared_sources(&expanded, &imports).unwrap();

    let header = fixture.0.join("local.h");
    fs::write(&header, "#define LOCAL_OFFSET 35\n").unwrap();
    assert!(crate::inputs::read_verification_inputs(&sidecar, &proof).is_err());
    fs::copy(original.join("local.h"), &header).unwrap();
    let artifact = fixture.0.join(".click/captures/main/main.c.i");
    fs::write(&artifact, "int answer(void) { return 43; }\n").unwrap();
    assert!(crate::inputs::read_verification_inputs(&sidecar, &proof).is_err());
}

/// A project unit for an external crate, locked by hand from the
/// committed adler2 artifact: the sidecar names the crate root by its own
/// relative path, verifies, and a changed crate file is refused by name.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn project_unit_loads_an_external_crate_offline() {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = fs::canonicalize(std::env::temp_dir())
        .unwrap()
        .join(format!(
            "click-rust-unit-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    let trial = crate::workspace_root().join("design/adler32/project/adler2");
    let upstream = crate::workspace_root().join("design/adler32/vendor/adler2-2.0.1");
    let crate_root = root.join("vendor/adler2-2.0.1");
    let proofs = root.join("proofs");
    fs::create_dir_all(crate_root.join("src")).unwrap();
    fs::create_dir_all(proofs.join(".click/captures/adler2/src")).unwrap();
    for file in ["src/lib.rs", "src/algo.rs"] {
        fs::copy(upstream.join(file), crate_root.join(file)).unwrap();
    }
    let artifact = fs::read(trial.join("../.click/captures/adler2/src/lib.rs.ullbc")).unwrap();
    fs::write(
        proofs.join(".click/captures/adler2/src/lib.rs.ullbc"),
        &artifact,
    )
    .unwrap();
    let proof = fs::read_to_string(trial.join("restoration.click"))
        .unwrap()
        .replace(
            "verifying \"../../vendor/adler2-2.0.1/src/lib.rs\";",
            "verifying \"../vendor/adler2-2.0.1/src/lib.rs\";",
        );
    let sidecar = proofs.join("restoration.click");
    fs::write(&sidecar, &proof).unwrap();
    let project_file = proofs.join(crate::project::FILE_NAME);
    fs::write(
        &project_file,
        serde_json::json!({"units": {"adler2": {
            "language": "rust",
            "root": "../vendor/adler2-2.0.1",
            "crate": {"name": "adler2", "edition": "2021", "features": ["std"],
                "roots": ["adler2::adler32_slice", "adler2::Adler32::from_checksum"],
                "files": ["src/lib.rs", "src/algo.rs"]},
            "sources": {"src/lib.rs": {}}
        }}})
        .to_string(),
    )
    .unwrap();
    crate::languages::rust::test_support::adler_lock(&proofs, &artifact);

    let load = || match crate::inputs::read_verification_inputs(&sidecar, &proof)? {
        crate::inputs::VerificationInput::PreparedProgram(program) => Ok(program),
        _ => Err("expected the unit's prepared crate".to_string()),
    };
    let program = load().unwrap();
    assert_eq!(
        program.logical_sources(),
        ["../vendor/adler2-2.0.1/src/lib.rs"]
    );
    let click_project = crate::inputs::read_click_project(&sidecar, &proof).unwrap();
    let verified =
        crate::surface::verify_program_prepared_project(&click_project, &program).unwrap();
    assert!(!verified.is_empty());

    fs::write(crate_root.join("src/algo.rs"), "// edited\n").unwrap();
    let error = load().unwrap_err();
    assert!(
        error.contains("algo.rs") && error.contains("differs from its import lock"),
        "{error}"
    );
    let _ = fs::remove_dir_all(&root);
}
