//! These frontend tests lower real calls with the checked stdarg declarations.
use crate::languages::c::{CSourceMap, source, syntax, target::CTarget};
use crate::surface::validation::variadic_types;
use std::collections::BTreeSet;

fn parse(source: &str) -> Result<syntax::CTranslationUnit, syntax::CSyntaxError> {
    syntax::parse_translation_unit_for_target(
        source,
        "f.c",
        &source::ExpandedLineMap::empty(),
        CTarget::SUPPORTED,
        &BTreeSet::new(),
        variadic_types,
    )
}

/// Inspect the lowered call itself. A substring check on a debug dump
/// would also accept a generated name containing "snprintf".
fn check_snprintf(unit: &syntax::CTranslationUnit, expected: &[&str]) {
    use crate::kernel::{ProgramExpression as Expr, ProgramStatement as Stmt};
    let kernel = unit.functions[0].to_kernel_function();
    let Stmt::Seq(body) = kernel.body() else {
        panic!("expected a call followed by a return")
    };
    let mut calls = body.iter().filter_map(|stmt| match stmt.as_ref() {
        Stmt::CallResult {
            function_name,
            arguments,
            ..
        } => Some((function_name, arguments)),
        _ => None,
    });
    let (name, args) = calls.next().expect("call in the return expression");
    assert_eq!(name, "snprintf");
    assert!(calls.next().is_none());
    let [_, _, _, list] = args.as_slice() else {
        panic!("expected three fixed arguments and the list")
    };
    let mut list = list;
    for &kind in expected {
        let Expr::EnumConstruct {
            variant, fields, ..
        } = list
        else {
            panic!("cons")
        };
        assert_eq!(variant, "Cons");
        let Expr::EnumConstruct {
            variant,
            fields: pair,
            ..
        } = &fields[0]
        else {
            panic!("pair")
        };
        assert_eq!(variant, "Arg");
        assert!(matches!(&pair[0], Expr::EnumConstruct { variant, .. } if variant == kind));
        assert!(matches!(&pair[1], Expr::Pack { .. }));
        list = &fields[1];
    }
    assert!(matches!(list, Expr::EnumConstruct { variant, .. } if variant == "Nil"));
}

#[test]
fn a_literal_format_snprintf_call_keeps_the_variadic_function() {
    let source = "int snprintf(char *buf, unsigned long size, const char *fmt, ...); \
        int f(char *buf, unsigned int n, const char *s) { return snprintf(buf, 8, \"%u%s\", n, s); }";
    let unit = parse(source).unwrap();
    assert!(unit.function_declarations.contains_key("snprintf"));
    check_snprintf(&unit, &["UInt", "ConstCharPtr"]);
}

#[test]
fn a_variable_format_and_a_wrong_rank_keep_the_actual_argument_type() {
    let prototype = "int snprintf(char *buf, unsigned long size, const char *fmt, ...);";
    for call in ["snprintf(buf, 8, fmt, n)", "snprintf(buf, 8, \"%lu\", n)"] {
        let source = format!(
            "{prototype} int f(char *buf, const char *fmt, unsigned int n) {{ return {call}; }}"
        );
        let unit = parse(&source).unwrap();
        check_snprintf(&unit, &["UInt"]);
    }
}

#[test]
fn imported_variadic_prototype_is_retained_and_refuses_an_unmodeled_variable_argument() {
    let prototype = "# 1 \"include/linux/report.h\" 1\nvoid report(const char *format, ...);\n# 1 \"lib/tu.c\" 2\n";
    let (source, map) = CSourceMap::decode(&format!(
        "{prototype}void keep(void) {{ report(\"x\", \"y\"); }}\n"
    ))
    .expect("line markers should decode");
    let unit = match syntax::parse_translation_unit_for_import_target(
        &source,
        "tu.c",
        &map,
        syntax::PromiseAttributes::Accept,
        CTarget::SUPPORTED,
        &BTreeSet::new(),
        variadic_types,
    ) {
        Ok(unit) => unit,
        Err(error) => panic!("variadic prototype should import: {error}"),
    };
    assert!(unit.function_declarations.contains_key("report"));
    assert_eq!(unit.functions.len(), 1);

    let (source, map) = CSourceMap::decode(&format!(
        "{prototype}void run(unsigned char *p) {{\n    report(\"x\", p);\n}}\n"
    ))
    .expect("line markers should decode");
    let error = match syntax::parse_translation_unit_for_import_target(
        &source,
        "tu.c",
        &map,
        syntax::PromiseAttributes::Accept,
        CTarget::SUPPORTED,
        &BTreeSet::new(),
        variadic_types,
    ) {
        Ok(_) => panic!("unsigned char pointers are distinct from plain char pointers"),
        Err(error) => error,
    };
    let rendered = error.to_string();
    assert!(rendered.contains("lib/tu.c:2"), "{rendered}");
    assert!(
        rendered.contains("argument 2 of `report` has type"),
        "{rendered}"
    );
}

#[test]
fn a_variadic_pointer_keeps_volatile_pointees_through_updates_and_inner_blocks() {
    for value in [
        "q",
        "q + 1",
        "(q = p)",
        "q++",
        "({ q; })",
        "({ volatile int *r = p; r; })",
        "READ_ONCE(q)",
        "WRITE_ONCE(q, p)",
    ] {
        let source = format!(
            "void first(int count, ...); void f(int *p, volatile int *q) {{ first(1, {value}); }}"
        );
        let Err(error) = parse(&source) else {
            panic!("accepted volatile pointee in {value}");
        };
        let diagnostic = error.to_string();
        assert!(
            diagnostic.contains("argument 2 of `first` points to volatile data"),
            "{value}: {diagnostic}"
        );
    }
    // Lvalue conversion drops volatile on the pointer object itself.
    parse(
        "void first(int count, ...); void f(int *p) { first(1, ({ int *volatile r = p; r; })); }",
    )
    .expect("the pointed-to int is unqualified");
}

mod scaling_tests {
    include!("../../../scaling_tests/surface/verification/c_frontend/variadic_tests.rs");
}

/// `pack` gives its operand no type. A bare number would read back as an
/// `Integer` and bare arithmetic is ambiguous, so both print the promoted type.
#[test]
fn a_packed_argument_prints_the_type_its_number_does_not_carry() {
    use crate::kernel::{ProgramExpression as Expr, ProgramStatement as Stmt};
    for (argument, printed) in [
        ("321", "pack((321 : int32))"),
        ("-5", "pack((-5 : int32))"),
        ("n", "pack(n)"),
        ("n + 1", "pack(((n + 1) : int32))"),
        ("n * 2", "pack(((n * 2) : int32))"),
        ("-n", "pack(((0 - n) : int32))"),
    ] {
        let unit = parse(&format!(
            "int snprintf(char *buf, unsigned long size, const char *fmt, ...); \
             int f(char *buf, int n) {{ return snprintf(buf, 8, \"%d\", {argument}); }}"
        ))
        .unwrap();
        let kernel = unit.functions[0].to_kernel_function();
        let Stmt::Seq(body) = kernel.body() else {
            panic!("expected a call followed by a return")
        };
        let list = body
            .iter()
            .find_map(|stmt| match stmt.as_ref() {
                Stmt::CallResult { arguments, .. } => arguments.last(),
                _ => None,
            })
            .expect("call in the return expression");
        let Expr::EnumConstruct { fields, .. } = list else {
            panic!("cons")
        };
        let Expr::EnumConstruct { fields: pair, .. } = &fields[0] else {
            panic!("pair")
        };
        let text = crate::surface::diagnostics::describe_program_expression(&pair[1]);
        assert_eq!(text, printed, "{argument}");
    }
}
