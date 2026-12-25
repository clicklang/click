//! A struct-typed member written whole in a contract is its value, as `*p`
//! is, never the address the member is stored at.

use super::*;

const TYPES: &str = "
    struct U { int a; int b; };
    struct V { int x; struct U t; };
    struct S { struct U t; struct V v; int z; };
    struct A { int xs[2]; };
    struct W { struct A t; int z; };
";

fn verify(body: &str, signature: &str, clauses: &str) -> Result<(), String> {
    let c = format!("{TYPES} int f({signature}) {{ {body} return 0; }}");
    let click = format!("verifying \"m.c\"; int f({signature}) {{ {clauses} }}");
    verify_c_sources(&click, &[("m.c", c.as_str())])
        .map(|_| ())
        .map_err(|error| error.report())
}

const ONE: &str = "struct S *s";
const TWO: &str = "struct S *s, struct S *q";

/// `S` holds a struct and `N` holds one that holds a struct.
const SMALL: &str = "
    struct U { int a; int b; };
    struct S { struct U t; int z; };
    struct V { int x; struct U t; };
    struct N { struct V v; };
";

#[track_caller]
fn assert_refused(body: &str, signature: &str, clauses: &str) {
    let c = format!("{SMALL} int f({signature}) {{ {body} return 0; }}");
    let click = format!("verifying \"m.c\"; int f({signature}) {{ {clauses} }}");
    let error = verify_c_sources(&click, &[("m.c", c.as_str())])
        .map(|_| ())
        .expect_err(clauses)
        .report();
    assert!(error.contains("unsuccessful search"), "{clauses}\n{error}");
}

#[test]
fn a_changed_struct_member_is_not_its_old_value() {
    for claim in ["s->t == old(s->t)", "s[0].t == old(s[0].t)"] {
        assert_refused(
            "s->t.b = 1;",
            ONE,
            &format!("owns *s; requires s->t.b == 0; ensures {claim};"),
        );
    }
}

#[test]
fn a_changed_struct_member_is_not_its_old_value_inside_a_proposition() {
    for claim in [
        "s->z == s->z implies s->t == old(s->t)",
        "forall (i: Integer) { s->t == old(s->t) }",
    ] {
        assert_refused(
            "s->t.b = 1;",
            ONE,
            &format!("owns *s; requires s->t.b == 0; ensures {claim};"),
        );
    }
}

#[test]
fn a_changed_nested_struct_member_is_not_its_old_value() {
    for claim in ["s->v.t == old(s->v.t)", "s->v == old(s->v)"] {
        assert_refused(
            "s->v.t.b = 1;",
            "struct N *s",
            &format!("owns *s; requires s->v.t.b == 0; ensures {claim};"),
        );
    }
}

#[test]
fn a_struct_member_copied_over_is_not_its_old_value() {
    assert_refused(
        "s->t = q->t;",
        TWO,
        "owns *s; views *q; requires s->t.b == 0; requires q->t.b == 1;
         ensures s->t == old(s->t);",
    );
    assert_refused("s->z = 1;", ONE, "owns *s; ensures s->t != old(s->t);");
}

#[test]
fn a_struct_member_has_its_fields_values() {
    for (body, signature, clauses) in [
        ("s->z = 1;", ONE, "owns *s; ensures s->t == old(s->t);"),
        ("s->z = 1;", ONE, "owns *s; ensures s[0].t == old(s[0].t);"),
        ("s->z = 1;", ONE, "owns *s; ensures s->v == old(s->v);"),
        (
            "s->t.b = 1;",
            ONE,
            "owns *s; requires s->t.b == 0; ensures s->t != old(s->t);",
        ),
        (
            "s->t.a = 1; s->t.b = 2;",
            ONE,
            "owns *s; ensures s->t == (struct U){ .a = 1, .b = 2 };",
        ),
        (
            "s->t = q->t;",
            TWO,
            "owns *s; views *q; ensures s->t == q->t;",
        ),
        // An explicit address is still an address.
        ("s->t.b = 1;", ONE, "owns *s; ensures &s->t == old(&s->t);"),
    ] {
        verify(body, signature, clauses).unwrap_or_else(|error| panic!("{clauses}\n{error}"));
    }
}

#[test]
fn a_struct_member_is_refused_where_no_struct_value_is_supported() {
    for (signature, claim, expected) in [
        (
            ONE,
            "[s->t] == [old(s->t)]",
            "cannot be a list element; name one of its fields, or write `&` before it",
        ),
        (
            ONE,
            "(s->t as uint64) == (old(s->t) as uint64)",
            "cannot be a cast operand; name one of its fields, or write `&` before it",
        ),
        (
            ONE,
            "(s->t, 1) == (old(s->t), 1)",
            "cannot be a tuple component; name one of its fields, or write `&` before it",
        ),
        (
            "struct W *s",
            "s->t == old(s->t)",
            "struct `A` has no value in a contract",
        ),
    ] {
        let error = verify("", signature, &format!("owns *s; ensures {claim};")).unwrap_err();
        assert!(error.contains(expected), "{claim}\n{error}");
    }
}

#[test]
fn a_struct_member_equation_expands_to_its_own_spelling() {
    let c = format!("{TYPES} int f({TWO}) {{ s->t = q->t; return 0; }}");
    let sources = [("m.c", c.as_str())];
    let source = format!(
        "verifying \"m.c\";
int f({TWO}) {{
    owns *s;
    views *q;
    ensures s->t == q->t;
}}
"
    );
    let claim = crate::surface::claim_labels::claim(&source, &sources, "ensures s->t == q->t;");
    let expanded = expand_c_claim_source_by_label(&source, &sources, &claim).unwrap();
    assert!(expanded.contains("have s->t == q->t by"), "{expanded}");
    crate::surface::check_audit_claim(
        &crate::surface::claim_labels::claim_after_expansion(&source, &expanded, &sources, &claim),
        true,
        || verify_c_sources(&expanded, &sources).map_err(|error| error.report()),
    )
    .unwrap();
}
