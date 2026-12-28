//! An imported contract is used only for the definition it was proved for.

use super::*;

/// Verifies `b.click`, which imports the contract of `k` that `a.click`
/// proves of `a.c`.
fn verify(imported: &str, a: &str, b: &str, claim: &str) -> Result<(), String> {
    let library = format!("verifying \"a.c\";\nint32 k() {{ ensures {imported}; }}\n");
    let entry =
        format!("import \"a.click\";\nverifying \"b.c\";\nint32 go() {{ ensures {claim}; }}\n");
    let project = ClickProject::new(
        "b.click",
        [
            ClickModuleSource::new("a.click", &library, []),
            ClickModuleSource::new("b.click", &entry, ["a.click".to_string()]),
        ],
    )
    .with_imported_c_sources([("a.c".to_string(), a.to_string())]);
    verify_c_sources(&library, &[("a.c", a)])
        .unwrap_or_else(|error| panic!("the imported contract holds of {a}: {}", error.message()));
    verify_c_project(&project, &[("b.c", b)])
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

#[test]
fn imported_contracts_apply_only_to_the_definition_they_were_proved_for() {
    // Each row's text comes before `static int k(void)` in `a.c` and in
    // `b.c`, then the body both give it.
    let rows = [
        ("", "", "return 1;", None),
        // Another line, and another declaration `k` does not reach.
        (
            "struct s { int x; };\n",
            "static int other(void) { return 2; }\nstruct s { int x; };\n",
            "struct s v; v.x = 1; return v.x;",
            None,
        ),
        (
            "static int h(void) { return 1; }\n",
            "static int h(void) { return 1; }\n",
            "return h();",
            None,
        ),
        (
            "#define W 1\n",
            "#define W 2\n",
            "return W;",
            Some("defines `k` the same way"),
        ),
        (
            "static int h(void) { return 1; }\n",
            "static int h(void) { return 2; }\n",
            "return h();",
            Some("defines `h` the same way"),
        ),
        (
            "static int h(void) { return 1; }\n",
            "static int h(void) { return 2; }\n",
            "int (*f)(void) = h; return f();",
            Some("defines `h` the same way"),
        ),
        (
            "static const int W = 1;\n",
            "static const int W = 2;\n",
            "return W;",
            Some("declare `W` differently"),
        ),
        (
            "struct s { char c; };\n",
            "struct s { char c; char d; };\n",
            "return (int)sizeof(struct s);",
            Some("declare `s` differently"),
        ),
    ];
    for (a, b, body, refused) in rows {
        let k = format!("static int k(void) {{ {body} }}\n");
        let a = format!("{a}{k}int ga(void) {{ return k(); }}\n");
        let b = format!("{b}{k}int go(void) {{ return k(); }}\n");
        let result = verify("result == 1", &a, &b, "result == 1");
        match refused {
            None => result.unwrap_or_else(|error| panic!("{b}: {error}")),
            Some(refused) => {
                let error = result.expect_err(&b);
                assert!(error.contains(refused), "{b}: {error}");
            }
        }
    }
}

#[test]
fn an_imported_contract_does_not_apply_to_another_function_of_its_name() {
    for (a, b) in [
        ("static int k(void)", "static int k(void)"),
        ("static inline int k(void)", "static inline int k(void)"),
        ("int k(void)", "static int k(void)"),
        ("int k(void)", "int k(void)"),
    ] {
        let error = verify(
            "result == 1",
            &format!("{a} {{ return 1; }}\nint ga(void) {{ return k(); }}\n"),
            &format!("{b} {{ return 2; }}\nint go(void) {{ return k(); }}\n"),
            "result == 1",
        )
        .expect_err("`go` returns 2");
        assert!(
            error.contains("imported from `a.click` was not proved for the definition in `b.c`"),
            "{a} and {b}: {error}"
        );
    }
    // The contract names a constant `k` does not read.
    let error = verify(
        "result == W",
        "static const int W = 1;\nstatic int k(void) { return 1; }\nint ga(void) { return k(); }\n",
        "static const int W = 2;\nstatic int k(void) { return 1; }\nint go(void) { return k(); }\n",
        "result == W",
    )
    .expect_err("`go` returns 1 and `W` is 2");
    assert!(error.contains("declare `W` differently"), "{error}");
}

#[test]
fn an_extern_contract_does_not_describe_a_static_function_the_sidecar_verifies() {
    let source = "static int k(void) { return 2; }\nint go(void) { return k(); }\n";
    let error = verify_c_sources(
        "verifying \"b.c\";\nextern int32 k() { ensures result == 1; }\nint32 go() { ensures result == 1; }\n",
        &[("b.c", source)],
    )
    .expect_err("`go` returns 2");
    assert!(
        error
            .message()
            .contains("external function `k` is also defined"),
        "{}",
        error.message()
    );
    verify_c_sources(
        "verifying \"b.c\";\nint32 go() { ensures result == 2; }\n",
        &[("b.c", source)],
    )
    .expect("the body of `k` is executed");
}

/// The module verifies `a.c` and `c.c`; the entry's `b.c` holds both.
#[test]
fn an_imported_contract_compares_functions_the_other_sidecar_verifies_in_another_file() {
    let library = "verifying \"a.c\";\nverifying \"c.c\";\n\
        int32 h() { ensures result == 1; }\nint32 k() { ensures result == 1; }\n";
    let entry = "import \"a.click\";\nverifying \"b.c\";\nint32 go() { ensures result == 1; }\n";
    let k = "int h(void);\nstatic int k(void) { return h(); }\n";
    let c = "static int u(void) { return 1; }\nint h(void) { return u(); }\n";
    for (other, refused) in [
        (c.to_string(), false),
        (c.replace("return 1", "return 2"), true),
    ] {
        let project = ClickProject::new(
            "b.click",
            [
                ClickModuleSource::new("a.click", library, []),
                ClickModuleSource::new("b.click", entry, ["a.click".to_string()]),
            ],
        )
        .with_imported_c_sources([
            ("a.c".to_string(), k.to_string()),
            ("c.c".to_string(), c.to_string()),
        ]);
        let b = format!("{other}{k}int go(void) {{ return k(); }}\n");
        match verify_c_project(&project, &[("b.c", &b)]) {
            Ok(_) => assert!(!refused, "{b}"),
            Err(error) => assert!(
                refused && error.message().contains("defines `u` the same way"),
                "{b}: {}",
                error.message()
            ),
        }
    }
}

/// `h` changes the `g` of `a.c`, and the `k` of `b.c` reads its own.
#[test]
fn an_imported_contract_does_not_apply_across_two_copies_of_a_static_object() {
    let library = "verifying \"a.c\" as a;\nvoid h() { owns a::g; ensures a::g == 1; }\n\
        int32 k() { owns a::g; ensures result == 1; }\n";
    let entry = "import \"a.click\";\nverifying \"b.c\" as a;\nverifying \"a.c\" as c;\n\
        int32 go() { owns a::g; ensures result == 1; }\n";
    let k = "static int k(void) { h(); return g; }\n";
    let a = format!("static int g;\nvoid h(void) {{ g = 1; }}\n{k}");
    let b = format!("static int g;\nvoid h(void);\n{k}int go(void) {{ g = 0; return k(); }}\n");
    let project = ClickProject::new(
        "b.click",
        [
            ClickModuleSource::new("a.click", library, []),
            ClickModuleSource::new("b.click", entry, ["a.click".to_string()]),
        ],
    )
    .with_imported_c_sources([("a.c".to_string(), a.clone())]);
    let error = verify_c_project(&project, &[("a.c", &a), ("b.c", &b)]).unwrap_err();
    assert!(
        (error.message()).contains("`a.c` and `b.c` each have their own `static` object `g`"),
        "{}",
        error.message()
    );
}

/// `a.click` proves a theorem of its `struct s`, and `b.c` declares another.
#[test]
fn an_import_is_refused_when_its_sources_declare_a_type_differently() {
    let library = "verifying \"a.c\";\n\
        theorem size() { ensures sizeof(struct s) == 4u64 by { close(); } }\n";
    let entry = "import \"a.click\";\nverifying \"b.c\";\nint32 go() { ensures result == 4; } by {\n\
        apply(size()); step_until(function.exit); close();\n}\n";
    let a = "struct s { int a; };\nint one(void) { return 1; }\n";
    for (declared, refused) in [("int a;", false), ("int a; int b;", true)] {
        let project = ClickProject::new(
            "b.click",
            [
                ClickModuleSource::new("a.click", library, []),
                ClickModuleSource::new("b.click", entry, ["a.click".to_string()]),
            ],
        )
        .with_imported_c_sources([("a.c".to_string(), a.to_string())]);
        let b =
            format!("struct s {{ {declared} }};\nint go(void) {{ return sizeof(struct s); }}\n");
        match verify_c_project(&project, &[("b.c", &b)]) {
            Ok(_) => assert!(!refused, "{b}"),
            Err(error) => assert!(
                refused
                    && error
                        .message()
                        .contains("`a.c` and `b.c` declare `s` differently"),
                "{b}: {}",
                error.message()
            ),
        }
    }
}

/// Two project files can compile one source with different options.
#[test]
fn an_imported_contract_does_not_apply_to_another_projects_build_of_its_source() {
    let library = "verifying \"a.c\";\nint32 k() { ensures result == 1; }\n";
    let entry = "import \"a.click\";\nverifying \"a.c\";\nint32 go() { ensures result == 1; }\n";
    let a = "int k(void) { return 1; }\nint go(void) { return k(); }\n";
    for (project, refused) in [("p", false), ("q", true)] {
        let projects = [("a.click", "p"), ("b.click", project)]
            .map(|(module, project)| (module.to_string(), project.to_string()));
        let project = ClickProject::new(
            "b.click",
            [
                ClickModuleSource::new("a.click", library, []),
                ClickModuleSource::new("b.click", entry, ["a.click".to_string()]),
            ],
        )
        .with_unit_projects(projects.into_iter().collect());
        match verify_c_project(&project, &[("a.c", a)]) {
            Ok(_) => assert!(!refused),
            Err(error) => assert!(
                refused
                    && error
                        .message()
                        .contains("not compiled by the same `click.project.json`"),
                "{}",
                error.message()
            ),
        }
    }
}
