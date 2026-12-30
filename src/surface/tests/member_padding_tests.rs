//! A clause leaves unwritten the padding of the objects it names, and no other
//! byte: an access whose index is bounded past them reads what it always did.

use crate::surface::verify_c_sources;

const DECLARATIONS: &str = "struct cell { int len; long data[4]; int tail; };
struct two { int a; int b; };
struct pairs { int len; long x; struct two p[4]; };
struct rec { char c; int x; };
struct outer { int len; struct rec r[3]; };
";

fn verdict(c: &str, click: &str) -> Result<(), String> {
    verify_c_sources(
        &format!("verifying \"x.c\";\n{click}"),
        &[("x.c", &format!("{DECLARATIONS}{c}"))],
    )
    .map(|_| ())
    .map_err(|error| error.to_string())
}

const ELEMENT: &str = "long f(struct cell *s, int i) { return s->data[i]; }";

#[test]
fn an_element_is_read_beside_a_member_with_padding() {
    let bounded = "requires 0 <= i and i < 4; ensures result == s->data[i]; }";
    let click =
        format!("int64 f(struct cell* s, int32 i) {{ views s->len; views s->data[0..4]; {bounded}");
    verdict(ELEMENT, &click).unwrap();
}

#[test]
fn a_padding_byte_at_an_index_is_not_read() {
    let c = "int f(struct rec *r, int i) { return ((unsigned char *)(void *)r)[8 * i + 1]; }";
    let read = |bound| {
        let click = format!(
            "int32 f(struct rec* r, int32 i) {{ views r[0..3]; requires {bound}; ensures 0 == 0; }}"
        );
        verdict(c, &click).unwrap_err()
    };
    let error = read("0 <= i and i < 3");
    assert!(error.contains("uninitialized"), "{error}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn a_bounded_index_reads_every_member_beside_padding() {
    let cell = "struct cell* s, int32 i";
    let pairs = "struct pairs* s, int32 i";
    let field = "int f(struct pairs *s, int i) { return s->p[i].b; }";
    let after = "int f(struct cell *s, int i) { s->data[i] = 1; return 0; }";
    for (c, result, parameters, clauses) in [
        (ELEMENT, "int64", cell, "owns s->len; owns s->data[0..4];"),
        (ELEMENT, "int64", cell, "views s->tail; owns s->data[0..4];"),
        (
            ELEMENT,
            "int64",
            cell,
            "views s->len; views s->tail; owns s->data[0..4];",
        ),
        (field, "int32", pairs, "views s->len; views s->p[0..4];"),
        (after, "int32", cell, "owns s->len; owns s->data[0..4];"),
    ] {
        let click = format!(
            "{result} f({parameters}) {{ {clauses} requires 0 <= i and i < 4; ensures 0 == 0; }}"
        );
        verdict(c, &click).unwrap_or_else(|error| panic!("{clauses}: {error}"));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn padding_under_a_clause_stays_unwritten() {
    let byte = |at: &str| {
        format!("int f(struct cell *s, int i) {{ return ((unsigned char *)(void *)s)[{at}]; }}")
    };
    let inner = "int f(struct outer *s, int i) { return ((unsigned char *)(void *)s)[8 * i + 5]; }";
    let run =
        "int f(struct rec *r, int i, int n) { return ((unsigned char *)(void *)(r + i))[1]; }";
    let cell = "struct cell* s, int32 i";
    let outer = "struct outer* s, int32 i";
    let recs = "struct rec* r, int32 i, int32 n";
    for (c, parameters, contract) in [
        (byte("i"), cell, "views *s; requires 4 <= i and i < 8;"),
        (byte("i"), cell, "views *s; requires 0 <= i and i < 5;"),
        (byte("i"), cell, "views *s; requires 40 <= i and i < 48;"),
        (
            inner.to_string(),
            outer,
            "views *s; requires 0 <= i and i < 3;",
        ),
        // A later clause's objects, and a number of them only the facts bound.
        (
            run.to_string(),
            recs,
            "views r[0..1]; views r[1..3]; requires 1 <= i and i < 3;",
        ),
        (
            run.to_string(),
            recs,
            "views r[0..n]; requires n <= 3; requires 0 <= i and i < n;",
        ),
        // The same struct seen as an array of itself.
        (run.to_string(), recs, "views *r; requires i == 0;"),
    ] {
        let click = format!("int32 f({parameters}) {{ {contract} ensures 0 == 0; }}");
        let error = verdict(&c, &click).expect_err(contract);
        assert!(error.contains("uninitialized"), "{contract}: {error}");
    }
}
