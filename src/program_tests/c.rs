use crate::languages::c::*;

#[test]
fn c_plain_char_qualified_pointee_casts_preserve_read_only_views() {
    use syntax::{CExpression, CStatement, InterfaceType};
    let functions = syntax::parse_functions_for_target(
        "const char *view(char *p) { return (const char *)p; }",
        crate::languages::c::target::CTarget::X86_64LinuxKernel,
    )
    .expect("a const-qualified pointee cast should parse");
    assert!(matches!(
        functions[0].body(),
        CStatement::Return(
            CExpression::Cast {
                interface_type: InterfaceType::Pointer(interned!(InterfaceType::Char(
                    crate::languages::c::syntax::PlainChar::Unsigned
                ))),
                pointee_constant: true,
                ..
            },
            _
        )
    ));

    crate::surface::verify_c_sources(
        r#"
        target "x86_64-unknown-linux-gnu";
        mode "kernel";
        verifying "cast.c";
        const char *view(char *p) { ensures result == p; }
        int read(char *p) {
            views p[0..1];
            ensures result == p[0];
        }
        "#,
        &[(
            "cast.c",
            "const char *view(char *p) { return (const char *)p; } int read(char *p) { return ((const char *)p)[0]; }",
        )],
    )
    .expect("qualified pointee casts should preserve identity and permit reads");
}

#[test]
fn c_plain_char_unsigned_promotion_verifies() {
    crate::surface::verify_c_sources(
        r#"
        target "x86_64-unknown-linux-gnu";
        mode "kernel";
        verifying "char.c";
        int promote() { ensures result == 256; }
        int compare() { ensures result == 1; }
        "#,
        &[("char.c", "int promote() { char c = 255; return c + 1; } int compare() { char c = 255; return c > 0; }")],
    ).expect("plain char must promote as an unsigned byte to int");
}

#[test]
fn c_plain_char_explicit_byte_pointer_casts_preserve_source_identity() {
    use syntax::{CExpression, CStatement, InterfaceType};
    let functions = syntax::parse_functions_for_target(
        "char *to_char(unsigned char *q) { return (char *)q; } unsigned char *to_byte(char *p) { return (unsigned char *)p; }",
        crate::languages::c::target::CTarget::X86_64LinuxKernel,
    ).expect("explicit casts between one-level byte pointers are valid C");
    for (function, expected) in functions.iter().zip([
        InterfaceType::Char(crate::languages::c::syntax::PlainChar::Unsigned).ptr(),
        InterfaceType::UInt8.ptr(),
    ]) {
        assert!(
            matches!(function.body(), CStatement::Return(CExpression::Cast { interface_type, .. }, _) if *interface_type == expected)
        );
    }
    crate::surface::verify_c_sources(
        r#"
        target "x86_64-unknown-linux-gnu";
        mode "kernel";
        verifying "cast.c";
        int to_char() { ensures result == 255; }
        int to_byte() { ensures result == 255; }
        "#,
        &[("cast.c", "int to_char() { unsigned char b = 255; char *p = (char *)&b; return *p; } int to_byte() { char b = 255; unsigned char *p = (unsigned char *)&b; return *p; }")],
    ).expect("explicit byte pointer casts preserve byte memory semantics");
}

#[test]
fn c_plain_char_cross_file_signatures_remain_distinct() {
    crate::surface::verify_c_sources(
        r#"
        verifying "a.c";
        verifying "b.c";
        int f(char *p) { ensures result == 0; }
        "#,
        &[
            ("a.c", "int f(char *p) { return 0; }"),
            (
                "b.c",
                "int f(unsigned char *p); int g(unsigned char *p) { return f(p); }",
            ),
        ],
    )
    .expect_err("cross-file signatures must preserve plain char pointer identity");
}

#[test]
fn c_const_aggregate_extern_declarations_must_match_definitions() {
    let error = crate::surface::verify_c_sources(
        r#"
        verifying "state.c";
        verifying "reader.c";
        int32 state_value() {
            ensures result == 7;
        }
        int32 read() {
            ensures result == 7;
        }
        "#,
        &[
            (
                "state.h",
                "struct state { int32 value; }; extern struct state shared;",
            ),
            (
                "state.c",
                "struct state { int32 value; }; const struct state shared = {7}; int32 state_value() { return shared.value; }",
            ),
            (
                "reader.c",
                "#include \"state.h\"\nint32 read() { return shared.value; }",
            ),
        ],
    )
    .expect_err("extern and definition const qualifiers must agree");
    assert!(
        error.message().contains("conflicting const qualifiers"),
        "{}",
        error.message()
    );
}

#[test]
fn c_links_incomplete_extern_arrays_to_complete_definitions() {
    crate::surface::verify_c_sources(
        r#"
        verifying "reader.c";
        verifying "definitions.c";

        int32 definitions_anchor() {
            requires values[0] == 2;
            ensures result == 2;
        }

        int32 run() {
            requires values[1] == 6;
            requires entries[0].value == 4;
            ensures result == 10;
        }
        "#,
        &[
            (
                "tables.h",
                r#"
                struct state {
                    int32 value;
                    uint8 ready;
                };
                extern int32 values[];
                extern struct state entries[];
                "#,
            ),
            (
                "reader.c",
                "#include \"tables.h\"\nint32 values[];\nint32 run() { return values[1] + entries[0].value; }",
            ),
            (
                "definitions.c",
                "#include \"tables.h\"\nint32 values[3] = {2, 6, 9};\nstruct state entries[2] = {{4, 1}, {5}};\nint32 definitions_anchor() { return values[0]; }\n",
            ),
        ],
    )
    .expect("incomplete extern arrays should link to complete definitions");
}

#[test]
fn c_links_incomplete_tentative_array_to_complete_tentative_definition() {
    crate::surface::verify_c_sources(
        r#"
        verifying "reader.c";
        verifying "definitions.c";

        int32 read() {
            requires values[1] == 0;
            ensures result == 0;
        }

        int32 definition_anchor() {
            requires values[0] == 0;
            ensures result == 0;
        }
        "#,
        &[
            (
                "reader.c",
                "int32 values[]; int32 read() { return values[1]; }",
            ),
            (
                "definitions.c",
                "int32 values[3]; int32 definition_anchor() { return values[0]; }",
            ),
        ],
    )
    .expect("an incomplete tentative array should link to a complete tentative definition");
}

#[test]
fn c_statement_expressions_preserve_order_and_value() {
    let functions = syntax::parse_functions(
        "int32 run(int32 value) { return ({ value = value + 1; value * 2; }); }",
    )
    .expect("GNU statement expressions should lower to sequenced C statements");
    let debug_body = format!("{:?}", functions[0].body());
    assert!(debug_body.contains("Assign"), "{debug_body}");
    assert!(debug_body.contains("value"), "{debug_body}");

    crate::surface::verify_c_sources(
        r#"
        verifying "statement-expression.c";
        int32 run() { ensures result == 4; }
        "#,
        &[(
            "statement-expression.c",
            "int32 run() { int32 value = 1; return ({ value = value + 1; value * 2; }); }",
        )],
    )
    .expect("statement expression assignment and final value should verify");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn signed_byte_proof_expansion_preserves_memory_and_negative_values() {
    let c = "int read(signed char *p) { return p[1] + 1; }";
    let proof = "verifying \"byte.c\"; int read(signed char *p) { views p[0..2]; ensures result == p[1] + 1; }";
    crate::surface::verify_c_sources(proof, &[("byte.c", c)]).unwrap();
    let expanded = crate::surface::expand_c_claim_source_by_label(
        proof,
        &[("byte.c", c)],
        &crate::surface::claim_labels::claim(proof, &[("byte.c", c)], "ensures"),
    )
    .unwrap();
    crate::surface::verify_c_sources(&expanded, &[("byte.c", c)]).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn anonymous_struct_local_proof_expands_and_reverifies() {
    let c = "typedef struct { int __val[2]; } __fsid_t; int use_local(void) { __fsid_t a = {{3, 7}}; __fsid_t b = a; b.__val[0] = 11; return a.__val[0] + b.__val[0] + b.__val[1]; }";
    let proof = "verifying \"anonymous.c\"; int use_local() { ensures result == 21; }";
    crate::surface::verify_c_sources(proof, &[("anonymous.c", c)]).unwrap();
    let expanded = crate::surface::expand_c_claim_source_by_label(
        proof,
        &[("anonymous.c", c)],
        &crate::surface::claim_labels::claim(proof, &[("anonymous.c", c)], "ensures"),
    )
    .unwrap();
    crate::surface::verify_c_sources(&expanded, &[("anonymous.c", c)]).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn struct_wide_array_proof_expands_and_reverifies() {
    let c = "struct words { char tag; unsigned long data[3]; }; unsigned long set(struct words *p, unsigned long value) { p->data[1] = value; return p->data[2]; }";
    let proof = "verifying \"wide.c\"; unsigned long set(struct words *p, unsigned long value) { owns p->data[1..2]; views p->data[2..3]; ensures p->data[1] == value; ensures result == old(p->data[2]); }";
    crate::surface::verify_c_sources(proof, &[("wide.c", c)]).unwrap();
    let expanded = crate::surface::expand_c_claim_source_by_label(
        proof,
        &[("wide.c", c)],
        &crate::surface::claim_labels::claim(
            proof,
            &[("wide.c", c)],
            "ensures p->data[1] == value",
        ),
    )
    .unwrap();
    crate::surface::verify_c_sources(&expanded, &[("wide.c", c)]).unwrap();
}

#[test]
fn c_nonnull_function_attributes_accept_parameter_indices_without_granting_ownership() {
    for attributes in [
        "__attribute__((nonnull))",
        "__attribute__((__nonnull__ (1, 2)))",
        "__attribute__((__nothrow__, __leaf__)) __attribute__((__nonnull__ (1)))",
    ] {
        let prototype = format!("extern int inspect(int *p, int *q) {attributes};");
        syntax::validate_header(&prototype, &source::ExpandedLineMap::empty()).unwrap();
        syntax::parse_functions(&format!("{prototype} int keep(int x) {{ return x; }}")).unwrap();
    }
    // `memset`'s contract implies `nonnull`, so the call is checked as usual.
    let c = "void *memset(void *s, int c, unsigned long n) __attribute__((nonnull(1)));
        void clear(unsigned char *p) { memset(p, 0, 1); }";
    let proof = |owns: &str| {
        format!("verifying \"nonnull.c\"; void clear(uint8 *p) {{ {owns} ensures 0 == 0; }}")
    };
    crate::surface::verify_c_sources(&proof("owns p[0..1];"), &[("nonnull.c", c)]).unwrap();
    assert!(crate::surface::verify_c_sources(&proof(""), &[("nonnull.c", c)]).is_err());
}

#[test]
fn c_restrict_pointer_qualifiers_preserve_pointer_types_without_alias_facts() {
    for qualifier in ["restrict", "__restrict", "__restrict__"] {
        let prototype = format!("extern int read(int *{qualifier} p, const int *{qualifier} q);");
        syntax::validate_header(&prototype, &source::ExpandedLineMap::empty()).unwrap();
        syntax::parse_functions(&format!(
            "{prototype} int read(int *p, const int *q) {{ return *p + *q; }}"
        ))
        .unwrap();
    }
    for source in ["restrict int bad;", "int bad(restrict int p);"] {
        assert!(syntax::parse_functions(source).is_err(), "{source}");
    }
    let c = "int read(int *restrict p); int read(int *p) { return *p; }";
    let proof = |views: &str| {
        format!("verifying \"restrict.c\"; int read(int *p) {{ {views} ensures 0 == 0; }}")
    };
    crate::surface::verify_c_sources(&proof("views p[0..1];"), &[("restrict.c", c)]).unwrap();
    assert!(crate::surface::verify_c_sources(&proof(""), &[("restrict.c", c)]).is_err());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn c_leaf_memory_proof_expands_and_reverifies() {
    let c = "__attribute__((__nothrow__, __leaf__)) int set(int *p) { *p = 7; return *p; }";
    let proof = "verifying \"leaf.c\"; int set(int *p) { owns p[0..1]; ensures p[0] == 7; ensures result == 7; }";
    crate::surface::verify_c_sources(proof, &[("leaf.c", c)]).unwrap();
    let expanded = crate::surface::expand_c_claim_source_by_label(
        proof,
        &[("leaf.c", c)],
        &crate::surface::claim_labels::claim(proof, &[("leaf.c", c)], "ensures p[0] == 7"),
    )
    .unwrap();
    crate::surface::verify_c_sources(&expanded, &[("leaf.c", c)]).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn c_const_pointer_fields_alias_proof_expands_and_reverifies() {
    let c = "struct holder { const int *value; }; int update(struct holder *h, int *p) { *p = 7; return h->value[0]; }";
    let proof = "verifying \"fields.c\"; int update(struct holder *h, int *p) { views h->value; owns p[0..1]; requires h->value == p; ensures result == 7; }";
    crate::surface::verify_c_sources(proof, &[("fields.c", c)]).unwrap();
    let expanded = crate::surface::expand_c_claim_source_by_label(
        proof,
        &[("fields.c", c)],
        &crate::surface::claim_labels::claim(proof, &[("fields.c", c)], "ensures"),
    )
    .unwrap();
    crate::surface::verify_c_sources(&expanded, &[("fields.c", c)]).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn c_const_pointer_fields_store_proof_expands_and_reverifies() {
    let c = "struct holder { const int *value; }; const int *set(struct holder *h, const int *p) { h->value = p; return h->value; }";
    let proof = "verifying \"fields.c\"; const int *set(struct holder *h, const int *p) { owns h->value; ensures result == p; ensures h->value == p; }";
    crate::surface::verify_c_sources(proof, &[("fields.c", c)]).unwrap();
    for label in ["ensures result == p", "ensures h->value == p"] {
        let expanded = crate::surface::expand_c_claim_source_by_label(
            proof,
            &[("fields.c", c)],
            &crate::surface::claim_labels::claim(proof, &[("fields.c", c)], label),
        )
        .unwrap();
        crate::surface::verify_c_sources(&expanded, &[("fields.c", c)]).unwrap();
    }
}

/// The one `noreturn` an optimizing import keeps: `compiletime_assert`'s
/// block-scope `error` declaration, whose calls Click proves unreachable.
#[test]
fn optimizing_imports_keep_the_compiletime_assert_declaration() {
    let source = "int32 guarded(int32 value) {\n    __attribute__((__noreturn__)) extern void __compiletime_assert_1(void) __attribute__((__error__(\"Unsupported access size.\")));\n    if (value)\n        __compiletime_assert_1();\n    return value;\n}\n";

    // Its reachable call still fails the proof.
    let import = crate::languages::c::compiler_import::PreparedCImport::for_test_with(
        "guarded.c",
        &format!("# 1 \"guarded.c\"\n{source}"),
        syntax::PromiseAttributes::Refuse,
    );
    let proof =
        "verifying \"guarded.c\";\nint32 guarded(int32 value) {\n    ensures result == value;\n}\n";
    let error = crate::surface::verify_c_prepared_sources(proof, &[import])
        .expect_err("a reachable call to the error declaration must fail");
    assert!(
        error.message().contains("is unreachable"),
        "{}",
        error.message()
    );
}

// System headers may declare va_list APIs unrelated to the selected body. The
// declaration-only type must survive aliases without granting a usable ABI.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn c_unused_builtin_va_list_prototypes_do_not_block_ordinary_bodies() {
    let source = "typedef __builtin_va_list A; typedef A B; \
                  int unrelated(B args); int identity(int x) { return x; }";
    let unit = syntax::parse_translation_unit_for_source(
        source,
        "opaque-header.c",
        &source::ExpandedLineMap::empty(),
    )
    .unwrap();
    assert_eq!(unit.functions.len(), 1);
    assert_eq!(unit.functions[0].name(), "identity");
    crate::surface::verify_c_sources(
        "verifying \"opaque-header.c\"; int identity(int x) { ensures result == x; }",
        &[("opaque-header.c", source)],
    )
    .unwrap();
}
