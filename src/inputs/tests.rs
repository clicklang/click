use super::*;

/// A sidecar's own `<sidecar>.import.json` is refused, with the project
/// unit that replaces it named, even when its sources would also load
/// without it.
#[test]
fn a_per_sidecar_import_config_is_refused_with_its_replacement() {
    let directory = tempfile::tempdir().unwrap();
    let sidecar = directory.path().join("main.click");
    let source = "verifying \"main.c\";\nint32 one() { ensures result == 1; }\n";
    fs::write(
        directory.path().join("main.c"),
        "int one(void) { return 1; }\n",
    )
    .unwrap();
    fs::write(&sidecar, source).unwrap();
    fs::write(directory.path().join("main.click.import.json"), "{}").unwrap();
    let error = read_verification_inputs(&sidecar, source).err().unwrap();
    assert!(error.contains("main.click.import.json"), "{error}");
    assert!(error.contains("per-sidecar import config"), "{error}");
    assert!(error.contains(crate::project::FILE_NAME), "{error}");
    assert_eq!(capture_sidecar(&sidecar).unwrap_err(), error);
}

/// A bare file name has an empty `Path::parent`; it selects the current
/// directory exactly as `./name` does. The command-line regression that
/// runs every subcommand on a bare name is
/// `every_cli_tool_accepts_a_bare_sidecar_name` in `src/bin/click.rs`.
#[test]
fn a_bare_sidecar_name_selects_the_current_directory() {
    assert_eq!(containing_directory(Path::new("a.click")), Path::new("."));
    assert_eq!(containing_directory(Path::new("./a.click")), Path::new("."));
    assert_eq!(
        containing_directory(Path::new("examples/a.click")),
        Path::new("examples")
    );
    assert_eq!(containing_directory(Path::new("/")), Path::new("."));
    let selection = select_sidecars(Path::new("a.click")).unwrap();
    assert_eq!(selection.projects[0].path, Path::new("a.click"));
}

/// A sidecar's imports resolve within its project: the nearest directory
/// holding a project file, or the sidecar's own directory when none does.
/// An import that leaves the project is refused, however the sidecar is
/// selected, and a directory selects every sidecar under it, grouped by
/// project.
#[test]
fn imports_resolve_within_the_sidecars_project() {
    let root = std::env::temp_dir().join(format!(
        "click-project-imports-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("tree/model")).unwrap();
    fs::create_dir_all(root.join("tree/insert")).unwrap();
    fs::create_dir_all(root.join("alone")).unwrap();
    fs::write(root.join("tree").join(crate::project::FILE_NAME), "{}\n").unwrap();
    fs::write(
        root.join("tree/model/model.click"),
        "spec enum Color { Red }\n",
    )
    .unwrap();
    let entry = "import \"../model/model.click\";\ntheorem red() { ensures true; }\n";
    fs::write(root.join("tree/insert/entry.click"), entry).unwrap();
    fs::write(
        root.join("alone/escape.click"),
        "import \"../tree/model/model.click\";\ntheorem red() { ensures true; }\n",
    )
    .unwrap();
    let canonical = fs::canonicalize(&root).unwrap();
    assert_eq!(
        sidecar_project_root(&root.join("tree/insert/entry.click")).unwrap(),
        canonical.join("tree")
    );
    assert_eq!(
        sidecar_project_root(&root.join("alone/escape.click")).unwrap(),
        canonical.join("alone")
    );
    assert_eq!(
        sidecar_project_root(Path::new("missing/nowhere.click")).unwrap(),
        PathBuf::from("missing")
    );
    read_click_project(&root.join("tree/insert/entry.click"), entry).unwrap();
    let escape = fs::read_to_string(root.join("alone/escape.click")).unwrap();
    let error = read_click_project(&root.join("alone/escape.click"), &escape).unwrap_err();
    assert!(error.contains("resolves outside project root"), "{error}");
    assert!(error.contains("its own project"), "{error}");

    let selection = select_sidecars(&root).unwrap();
    let projects = selection
        .projects
        .iter()
        .map(|project| (project.root.clone(), project.sidecars.clone()))
        .collect::<Vec<_>>();
    assert_eq!(
        projects,
        [
            (
                canonical.join("alone"),
                vec![canonical.join("alone/escape.click")]
            ),
            (
                canonical.join("tree"),
                vec![canonical.join("tree/insert/entry.click")]
            ),
        ]
    );
    let part = select_sidecars(&root.join("tree/insert")).unwrap();
    assert_eq!(part.projects[0].root, canonical.join("tree"));
    assert_eq!(part.projects[0].path, canonical.join("tree/insert"));
    let _ = fs::remove_dir_all(&root);
}

/// A declaration module beside its importers is not a directory entry:
/// it owns no claim, and a sidecar that owns any (a `verifying` source,
/// a theorem, a C function proof) is still selected.
#[test]
fn directory_selection_skips_declaration_modules() {
    let root = std::env::temp_dir().join(format!(
        "click-declaration-modules-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).unwrap();
    // Directory selection canonicalizes paths; macOS temp directories
    // commonly start at /var but resolve beneath /private/var.
    let root = fs::canonicalize(root).unwrap();
    let module = "// Shared resources.\nimport \"other.click\";\n\
            spec enum Shade { Light, Dark(int32) }\n\
            abstract resource token(p: int32*);\n\
            resource cell(p: int32*) { owns p[0..1]; }\n\
            function twice(x: int32) -> int32 { x + x }\n";
    let theorem = "theorem reflexive(x: int32) { ensures x == x by { close(); } }\n";
    let entry = "import \"module.click\";\nverifying \"answer.c\";\n\
            int32 answer() { ensures result == 1; }\n";
    fs::write(
        root.join("api.interface.click"),
        "int32 g() { ensures result == 1; }",
    )
    .unwrap();
    fs::write(root.join("proof.interface.click"), theorem).unwrap();
    fs::write(root.join("module.click"), module).unwrap();
    fs::write(root.join("theorems.click"), theorem).unwrap();
    fs::write(root.join("entry.click"), entry).unwrap();
    assert!(crate::surface::click_source_is_declaration_module(module));
    assert!(!crate::surface::click_source_is_declaration_module(theorem));
    assert!(!crate::surface::click_source_is_declaration_module(entry));
    assert!(!crate::surface::click_source_is_declaration_module(
        "resource cell(p: int32*) { owns p[0..1]; }\nint32 f() { ensures result == 0; }\n"
    ));
    let selection = select_sidecars(&root).unwrap();
    assert_eq!(
        selection.sidecars().collect::<Vec<_>>(),
        vec![
            root.join("entry.click"),
            root.join("proof.interface.click"),
            root.join("theorems.click")
        ]
    );
    fs::remove_dir_all(&root).unwrap();
}

/// The walk skips hidden directories, `target`, and symbolic links, but a
/// file with a claim there is selected when a selected sidecar imports it,
/// even through a declaration module: the import assumes the claim.
#[test]
fn directory_selection_includes_skipped_files_a_sidecar_imports() {
    let root = std::env::temp_dir().join(format!(
        "click-skipped-imports-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let _ = fs::remove_dir_all(&root);
    for directory in [".lib", "target", ".real"] {
        fs::create_dir_all(root.join(directory)).unwrap();
    }
    let root = fs::canonicalize(root).unwrap();
    let theorem = "theorem reflexive(x: int32) { ensures x == x by { close(); } }\n";
    for file in [
        ".lib/used.click",
        ".lib/unused.click",
        "target/used.click",
        ".real/used.click",
    ] {
        fs::write(root.join(file), theorem).unwrap();
    }
    fs::write(
        root.join(".lib/module.click"),
        "import \"used.click\";\nimport \"module.click\";\n",
    )
    .unwrap();
    let mut imports = vec![".lib/module.click", "target/used.click"];
    let mut expected = vec![
        root.join(".lib/used.click"),
        root.join("entry.click"),
        root.join("target/used.click"),
    ];
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        symlink(root.join(".real"), root.join("linked")).unwrap();
        imports.push("linked/used.click");
        expected.insert(1, root.join(".real/used.click"));
        fs::write(root.join(".real/file.click"), theorem).unwrap();
        symlink(root.join(".real/file.click"), root.join("file.click")).unwrap();
        imports.push("file.click");
        expected.insert(1, root.join(".real/file.click"));
    }
    let imports = imports
        .iter()
        .map(|import| format!("import \"{import}\";\n"))
        .collect::<String>();
    fs::write(root.join("entry.click"), format!("{imports}{theorem}")).unwrap();
    let selection = select_sidecars(&root).unwrap();
    let mut selected = selection.sidecars().collect::<Vec<_>>();
    selected.sort();
    assert_eq!(selected, expected);
    fs::remove_dir_all(&root).unwrap();
}

/// `click audit` and `click expand` load a lone sidecar's C sources under
/// the target `click verify` selects, including one an imported module
/// declares: under the kernel target, `__KERNEL__` brings in a header the
/// user-space target would not collect.
#[test]
fn lone_sidecar_inputs_use_an_imported_modules_target() {
    let root = std::env::temp_dir().join(format!(
        "click-imported-target-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    fs::create_dir_all(&root).unwrap();
    fs::write(
        root.join("settings.click"),
        "target \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\n",
    )
    .unwrap();
    let click = "import \"settings.click\";\nverifying \"k.c\";\n";
    let path = root.join("main.click");
    fs::write(&path, click).unwrap();
    fs::write(
        root.join("k.c"),
        "#ifdef __KERNEL__\n#include \"kern.h\"\n#endif\nint answer(void) { return 1; }\n",
    )
    .unwrap();
    fs::write(root.join("kern.h"), "int kernel_helper(void);\n").unwrap();
    let VerificationInput::Bundle(sources) = read_verification_inputs(&path, click).unwrap() else {
        panic!("a lone sidecar without a manifest reads a source bundle");
    };
    assert!(
        sources.iter().any(|(name, _)| name == "kern.h"),
        "{:?}",
        sources.iter().map(|(name, _)| name).collect::<Vec<_>>()
    );
    fs::remove_dir_all(&root).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn project_config_selects_pthread_without_sidecar_profile_directives() {
    let root = std::env::temp_dir().join(format!(
        "click-project-profile-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    fs::create_dir_all(&root).unwrap();
    let click = "verifying \"answer.c\";\nint32 answer() { ensures result == 1; }\n";
    let path = root.join("answer.click");
    fs::write(&path, click).unwrap();
    fs::write(
        root.join("answer.c"),
        "#include <pthread.h>\nint answer(void) { return 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("click.project.json"),
        r#"{"target":"x86_64-unknown-linux-gnu","runtime":"modeled-pthread"}"#,
    )
    .unwrap();
    let project = read_click_project(&path, click).unwrap();
    let VerificationInput::Bundle(sources) =
        read_verification_inputs_for_project(&path, click, &project).unwrap()
    else {
        panic!("a project without an import manifest loads its C source bundle");
    };
    let verified = crate::surface::verify_c_project(&project, &source_refs(&sources)).unwrap();
    assert_eq!(verified.len(), 1);
    assert!(
        verified[0]
            .selection
            .as_ref()
            .unwrap()
            .modeled_pthread_binding
            .is_some()
    );
    assert_eq!(
        crate::surface::selected_project_c_target(&project)
            .unwrap()
            .name(),
        "x86_64-unknown-linux-gnu (userspace)"
    );

    fs::write(
        root.join("click.project.json"),
        r#"{"target":"x86_64-unknown-linux-gnu"}"#,
    )
    .unwrap();
    let without_runtime = read_click_project(&path, click).unwrap();
    let ordinary =
        crate::surface::verify_c_project(&without_runtime, &source_refs(&sources)).unwrap();
    assert_ne!(verified[0].artifact_identity, ordinary[0].artifact_identity);
    assert!(
        ordinary[0]
            .selection
            .as_ref()
            .unwrap()
            .modeled_pthread_binding
            .is_none()
    );

    let conflicting = click.replacen(
        "verifying",
        "target \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\nverifying",
        1,
    );
    fs::write(&path, &conflicting).unwrap();
    let project = read_click_project(&path, &conflicting).unwrap();
    assert!(
        crate::surface::selected_project_c_target(&project)
            .unwrap_err()
            .message()
            .contains("project config")
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn project_config_refuses_the_retired_resource_semantics_setting() {
    let root = std::env::temp_dir().join(format!(
        "click-project-resource-semantics-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    fs::create_dir_all(&root).unwrap();
    let path = root.join("entry.click");
    let click = "verifying \"entry.c\";\n";
    fs::write(&path, click).unwrap();
    fs::write(root.join("entry.c"), "int answer(void) { return 1; }\n").unwrap();
    for setting in ["authority", "legacy"] {
        fs::write(
            root.join("click.project.json"),
            format!(r#"{{"resource_semantics":"{setting}"}}"#),
        )
        .unwrap();
        let error = read_click_project(&path, click).unwrap_err();
        assert!(
            error.contains("retired migration setting") && error.contains("remove it"),
            "{error}"
        );
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn project_config_accepts_its_optimization_level() {
    let root = std::env::temp_dir().join(format!(
        "click-project-optimization-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    fs::create_dir_all(&root).unwrap();
    let path = root.join("entry.click");
    let click = "verifying \"entry.c\";\n";
    fs::write(&path, click).unwrap();
    fs::write(root.join("entry.c"), "int answer(void) { return 1; }\n").unwrap();
    fs::write(root.join("click.project.json"), r#"{"optimization":"-O0"}"#).unwrap();
    read_click_project(&path, click).expect("a project naming its optimization level");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn nearest_ancestor_project_file_supplies_the_profile() {
    let root = std::env::temp_dir().join(format!(
        "click-ancestor-profile-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let nested = root.join("proofs/nested");
    fs::create_dir_all(&nested).unwrap();
    fs::write(
        root.join("click.project.json"),
        r#"{"target":"x86_64-unknown-linux-gnu","runtime":"modeled-pthread"}"#,
    )
    .unwrap();
    let click = "verifying \"answer.c\";\nint32 answer() { ensures result == 1; }\n";
    let path = nested.join("answer.click");
    fs::write(&path, click).unwrap();
    let project = read_click_project(&path, click).unwrap();
    let profile = project.c_profile().expect("the ancestor's profile");
    assert_eq!(
        profile.target,
        Some(crate::languages::c::target::CTarget::X86_64LinuxUserspace)
    );
    fs::remove_dir_all(&root).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn a_project_file_supplies_its_profile_to_sidecars_in_subdirectories() {
    let root = std::env::temp_dir().join(format!(
        "click-project-root-profile-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let nested = root.join("nested");
    fs::create_dir_all(&nested).unwrap();
    fs::write(
        root.join("click.project.json"),
        r#"{"target":"x86_64-unknown-linux-gnu","runtime":"modeled-pthread"}"#,
    )
    .unwrap();
    let click = "verifying \"answer.c\";\nint32 answer() { ensures result == 1; }\n";
    let path = nested.join("answer.click");
    fs::write(&path, click).unwrap();
    fs::write(
        nested.join("answer.c"),
        "#include <pthread.h>\nint answer(void) { return 1; }\n",
    )
    .unwrap();
    let project = read_click_project(&path, click).unwrap();
    let VerificationInput::Bundle(sources) =
        read_verification_inputs_for_project(&path, click, &project).unwrap()
    else {
        panic!("nested sidecar should use the root-configured bundle");
    };
    crate::surface::verify_c_project(&project, &source_refs(&sources)).unwrap();
    // A project file in the subdirectory makes it a project of its own:
    // the nearest file wins.
    fs::write(nested.join("click.project.json"), r#"{"mode":"kernel"}"#).unwrap();
    assert_eq!(
        sidecar_project_root(&path).unwrap(),
        fs::canonicalize(&nested).unwrap()
    );
    let project = read_click_project(&path, click).unwrap();
    assert_eq!(
        project.c_profile().and_then(|profile| profile.target),
        Some(crate::languages::c::target::CTarget::X86_64LinuxKernel)
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn mdtest_recognized_fences_reject_malformed_metadata() {
    let path = Path::new("bad.md");
    for source in [
        "```c\nint main() {}\n```\n",
        "```c filename=\nint main() {}\n```\n",
        "```c filename=a.c extra\nint main() {}\n```\n",
        "```cpp filename=demo.cpp function=demo\nint demo() {}\n```\n",
        "```cpp filename=../demo.cpp function=demo profile=normal_only\nint demo() {}\n```\n",
        "```cpp filename=demo.cpp function=demo profile=unknown\nint demo() {}\n```\n",
        "```click extra\nverifying a.c;\n```\n",
        "```expect extra\npass\n```\n",
    ] {
        assert!(parse_mdtest(path, source).is_err(), "{source}");
    }
    for setting in ["authority", "legacy"] {
        let error = parse_mdtest(
            path,
            &format!("```click resource_semantics={setting}\nverifying a.c;\n```\n"),
        )
        .unwrap_err();
        assert!(error.contains("retired migration setting"), "{error}");
    }
}

#[test]
fn mdtest_cpp_fence_selects_a_single_imported_translation_unit() {
    let path = Path::new("cpp.md");
    let source = "```cpp filename=demo.cpp function=demo profile=scalar_int32\nint demo() { throw 7; }\n```\n```click\nverifying \"demo.cpp\";\n```\n```expect\npass\n```\n";
    let mdtest = parse_mdtest(path, source).unwrap();
    assert_eq!(mdtest.c_sources, Vec::new());
    assert_eq!(mdtest.cpp_source.unwrap().profile, "scalar_int32");
    let mixed = "```c filename=demo.c\nint demo();\n```\n```cpp filename=demo.cpp function=demo profile=normal_only\nint demo();\n```\n";
    assert!(parse_mdtest(path, mixed).is_err());
    let duplicate = "```cpp filename=a.cpp function=a profile=normal_only\nint a();\n```\n```cpp filename=b.cpp function=b profile=normal_only\nint b();\n```\n";
    assert!(parse_mdtest(path, duplicate).is_err());
    let several =
        "```cpp filename=a.cpp function=a;b profile=normal_only\nint a();\nint b();\n```\n";
    assert_eq!(
        parse_mdtest(path, several)
            .unwrap()
            .cpp_source
            .unwrap()
            .functions,
        ["a", "b"]
    );
    let empty = "```cpp filename=a.cpp function=a; profile=normal_only\nint a();\n```\n";
    assert!(parse_mdtest(path, empty).is_err());
}

#[test]
fn mdtest_rejects_duplicate_c_filenames_but_ignores_unrelated_fences() {
    let duplicate = "```c filename=a.c\nint a;\n```\n```c filename=a.c\nint b;\n```\n";
    assert!(parse_mdtest(Path::new("duplicate.md"), duplicate).is_err());

    let source = "```rust ignore\nfn main() {}\n```\n```c filename=a.c\nint a;\n```\n";
    let mdtest = parse_mdtest(Path::new("mixed.md"), source).unwrap();
    assert_eq!(
        mdtest.c_sources,
        vec![("a.c".to_string(), "int a;".to_string())]
    );
}

#[test]
fn mdtest_coordinates_and_replacement_preserve_the_container() {
    let markdown = "before\n```click\nstep();\n```\nafter\n";
    let mdtest = parse_mdtest(Path::new("container.md"), markdown).unwrap();
    assert!(mdtest.click_line(2).is_err());
    assert_eq!(mdtest.click_line(3), Ok(1));
    assert!(mdtest.click_line(4).is_err());
    assert_eq!(
        mdtest.replace_click_source(markdown, "step();\n").unwrap(),
        "before\n```click\nstep();\n```\nafter\n"
    );

    let no_trailing_newline = markdown.trim_end();
    let mdtest = parse_mdtest(Path::new("container.md"), no_trailing_newline).unwrap();
    let replaced = mdtest
        .replace_click_source(no_trailing_newline, "close();")
        .unwrap();
    assert!(!replaced.ends_with('\n'));
    assert!(
        mdtest
            .replace_click_source(&markdown.replace("step();", "close();"), "close();")
            .is_err()
    );
}

#[test]
fn sidecars_load_only_declared_sources_and_resolve_relative_paths() {
    let root = std::env::temp_dir().join(format!(
        "click-source-loading-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let project = root.join("project");
    fs::create_dir_all(&project).unwrap();
    fs::write(root.join("actual.c"), "int32 actual() { return 1; }").unwrap();
    fs::write(project.join("unrelated.c"), "this is not C").unwrap();
    let click_path = project.join("proof.click");
    let click_source = "verifying \"../actual.c\";\n";

    let sources = read_verifying_sources(&click_path, click_source).unwrap();
    assert_eq!(
        sources,
        vec![(
            "../actual.c".to_string(),
            "int32 actual() { return 1; }".to_string()
        )]
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sidecars_load_transitive_local_headers_after_declared_sources() {
    let root = std::env::temp_dir().join(format!(
        "click-source-header-loading-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let project = root.join("project");
    fs::create_dir_all(project.join("include")).unwrap();
    fs::write(
        project.join("main.c"),
        "#include \"include/types.h\"\nint32 main() { return 1; }\n",
    )
    .unwrap();
    fs::write(
        project.join("include/types.h"),
        "#include \"common.h\"\ntypedef int32 index_t;\n",
    )
    .unwrap();
    fs::write(
        project.join("include/common.h"),
        "struct pair { int32 value; };\n",
    )
    .unwrap();
    // Both roots include the same header and it includes another header.
    fs::write(project.join("other.c"), "#include \"include/types.h\"\n").unwrap();
    let click_path = project.join("proof.click");
    let sources =
        read_verifying_sources(&click_path, "verifying \"main.c\"; verifying \"other.c\";")
            .unwrap();
    assert_eq!(
        sources
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["main.c", "other.c", "include/types.h", "include/common.h"]
    );
    fs::remove_dir_all(root).unwrap();
}

/// A compiler opens `link/..` as the parent of the link's target, not as the
/// directory that holds the link.
#[cfg(unix)]
#[test]
fn an_include_may_not_step_back_over_a_symbolic_link() {
    let root = std::env::temp_dir().join(format!("click-linked-include-{}", std::process::id()));
    fs::create_dir_all(root.join("sub/deep")).unwrap();
    std::os::unix::fs::symlink(root.join("sub/deep"), root.join("link")).unwrap();
    for (directory, value) in [("", 7), ("sub/", 5), ("sub/deep/", 3)] {
        let header = format!("static inline int32 n(void) {{ return {value}; }}\n");
        fs::write(root.join(format!("{directory}x.h")), header).unwrap();
    }
    fs::write(root.join("sub/deep/back.h"), "#include \"../x.h\"\n").unwrap();
    let load = |source: &str, text: &str| {
        fs::write(root.join(source), text).unwrap();
        let sidecar = format!("verifying \"{source}\";");
        read_verifying_sources(&root.join("proof.click"), &sidecar)
    };
    for (source, text) in [
        ("main.c", "#include \"link/../x.h\"\n"),
        // The header holding the include was itself reached over the link.
        ("main.c", "#include \"link/back.h\"\n"),
        ("link/main.c", "#include \"../x.h\"\n"),
    ] {
        let error = load(source, text).expect_err(text);
        assert!(
            error.contains("steps back over the symbolic link `link`"),
            "{error}"
        );
    }
    for (text, value) in [
        ("#include \"sub/deep/../x.h\"\n", "5"),
        ("#include \"link/x.h\"\n", "3"),
    ] {
        let sources = load("main.c", text).unwrap();
        assert!(sources[1].1.contains(value), "{sources:?}");
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn click_modules_load_transitively_with_stable_relative_identities() {
    let root = std::env::temp_dir().join(format!(
        "click-module-loading-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    fs::create_dir_all(root.join("models")).unwrap();
    fs::write(
        root.join("models/base.click"),
        "function base(x: int32) -> int32 { x }",
    )
    .unwrap();
    fs::write(
        root.join("models/mid.click"),
        "import \"base.click\"; function mid(x: int32) -> int32 { base(x) }",
    )
    .unwrap();
    let entry = root.join("entry.click");
    let source = "import \"models/mid.click\"; theorem ok() { ensures mid(0) == 0 by { reveal(mid(0)); reveal(base(0)); close(); } }";
    fs::write(&entry, source).unwrap();
    let project = read_click_project(&entry, source).unwrap();
    assert_eq!(project.entry(), "entry.click");
    assert_eq!(
        project
            .modules()
            .iter()
            .map(|module| module.identity())
            .collect::<Vec<_>>(),
        ["entry.click", "models/base.click", "models/mid.click"]
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn click_module_loader_reports_missing_and_escaping_import_sites() {
    let root = std::env::temp_dir().join(format!(
        "click-module-errors-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    let project_dir = root.join("project");
    fs::create_dir_all(&project_dir).unwrap();
    let entry = project_dir.join("entry.click");
    let missing = "\nimport \"missing.click\";";
    fs::write(&entry, missing).unwrap();
    let error = read_click_project(&entry, missing).unwrap_err();
    assert!(error.contains("entry.click:2:1"), "{error}");
    assert!(error.contains("missing.click"), "{error}");

    fs::write(
        root.join("outside.click"),
        "theorem outside() { ensures 0 == 0 by close(); }",
    )
    .unwrap();
    let escape = "import \"../outside.click\";";
    fs::write(&entry, escape).unwrap();
    let error = read_click_project(&entry, escape).unwrap_err();
    assert!(error.contains("outside project root"), "{error}");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn click_module_loader_rejects_cycles_before_parsing_proofs() {
    let root = std::env::temp_dir().join(format!(
        "click-module-cycle-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("test")
    ));
    fs::create_dir_all(&root).unwrap();
    let a = root.join("a.click");
    fs::write(&a, "import \"b.click\";").unwrap();
    fs::write(root.join("b.click"), "import \"a.click\";").unwrap();
    let error = read_click_project(&a, "import \"b.click\";").unwrap_err();
    assert!(error.contains("a.click -> b.click -> a.click"), "{error}");
    fs::remove_dir_all(root).unwrap();
}

/// Plain `char` is unsigned in kernel mode, so what a sidecar proves there
/// does not hold of the same text in user space.
#[test]
fn an_import_verified_for_another_c_target_is_refused() {
    let root = std::env::temp_dir().join(format!("click-import-target-{}", std::process::id()));
    fs::create_dir_all(root.join("sub")).unwrap();
    let config = |mode: &str| format!(r#"{{"target":"x86_64-unknown-linux-gnu"{mode}}}"#);
    let kernel = config(r#","mode":"kernel""#);
    fs::write(root.join("click.project.json"), config("")).unwrap();
    let theorem = "verifying \"a.c\";\n\
        theorem t(p: struct s*) { ensures p->a >= 0 by { close(); } }\n";
    let contract = "verifying \"a.c\";\nint32 k() { ensures result == 255; }\n";
    let entry = "import \"sub/a.click\";\nverifying \"sub/a.c\";\nint32 go() { ensures true; }\n";
    fs::write(
        root.join("sub/a.c"),
        "struct s { char a; };\nint k(void) { char c = -1; return c; }\nint go(void) { return k(); }\n",
    )
    .unwrap();
    fs::write(root.join("b.click"), entry).unwrap();
    for library in [theorem, contract] {
        fs::write(root.join("sub/a.click"), library).unwrap();
        for (inner, refused) in [(kernel.clone(), true), (config(""), false)] {
            fs::write(root.join("sub/click.project.json"), inner).unwrap();
            match read_click_project(&root.join("b.click"), entry) {
                Ok(_) => assert!(!refused, "{library}"),
                Err(error) => assert!(
                    refused && error.contains("`sub/a.click` is verified for the C target"),
                    "{library}: {error}"
                ),
            }
        }
    }
    // A sidecar's own directives select its target too.
    fs::write(root.join("sub/click.project.json"), "{}").unwrap();
    fs::write(root.join("click.project.json"), "{}").unwrap();
    let directives = format!("target \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\n{entry}");
    let error = read_click_project(&root.join("b.click"), &directives).unwrap_err();
    assert!(error.contains("cannot import it"), "{error}");
    fs::remove_dir_all(root).unwrap();
}

/// An imported sidecar has the target its own imports select, not one that
/// another import of the entry selects.
#[test]
fn an_import_has_only_the_c_target_its_own_imports_select() {
    let root = tempfile::tempdir().unwrap();
    let root = root.path();
    fs::write(root.join("click.project.json"), "{}").unwrap();
    let kernel = "target \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\n";
    fs::write(root.join("kernel.click"), kernel).unwrap();
    let entry = "import \"a.click\";\nimport \"kernel.click\";\n";
    fs::write(root.join("b.click"), entry).unwrap();
    for (import, refused) in [("", true), ("import \"kernel.click\";\n", false)] {
        let library = format!("{import}theorem t() {{ ensures 0 == 0; }}\n");
        fs::write(root.join("a.click"), library).unwrap();
        match read_click_project(&root.join("b.click"), entry) {
            Ok(_) => assert!(!refused, "{import}"),
            Err(error) => assert!(
                refused && error.contains("`a.click` is verified for the C target"),
                "{import}: {error}"
            ),
        }
    }
}
