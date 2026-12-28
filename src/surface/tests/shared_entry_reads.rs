//! A contract that can acquire memory other threads write may use entry
//! values only of memory its function holds then.

use super::*;

const C: &str = "
    #include <pthread.h>
    struct pt { int x; int y; };
    struct ct { pthread_mutex_t mu; int value; int b[4]; struct pt *r; };
    int ga[4]; int gv; static const int tbl[3] = {1, 2, 3};
";

const CLICK: &str = "
    target \"x86_64-unknown-linux-gnu\";
    runtime \"modeled-pthread\";
    verifying \"m.c\";
    predicate low(p: int32*) { p[0] < 9 }
    function first(p: int32*) -> int32 { p[0] }
    resource kept(p: int32*) { field n: int32; owns p[0..1]; fact p[0] == n; }
    function sum(p: int32*, n: int32) -> int32 { (0..n).fold(0, |total, k| { total + p[k] }) }
    resource cell(p: int32*) { owns p[0..1]; }
    resource nested(p: int32*) { owns cell(p); }
    resource some(p: int32*) { if p != 0 { owns p[0..1]; } }
    resource flagged(p: int32*, k: int32) { if k != 0 { owns p[0..1]; } }
    resource right(c: struct ct*) { owns mutex_use(&c->mu); }
    resource wrapped(c: struct ct*) { owns right(c); }
";

const PARAMETERS: &str =
    "struct ct *c, struct pt *s, int *p, int *q, int n, int i, struct pt v, unsigned u, unsigned h";
const RIGHT: &str = "mutex_use(&c->mu)";

fn verify(right: &str, clauses: &[&str]) -> Result<(), String> {
    let mut c = C.to_owned();
    let mut click = CLICK.to_owned();
    for (index, clauses) in clauses.iter().enumerate() {
        c += &format!("void f{index}({PARAMETERS}) {{}}\n");
        click += &format!("void f{index}({PARAMETERS}) {{ {right} {clauses} ensures 0 == 0; }}\n");
    }
    verify_c_sources(&click, &[("m.c", c.as_str())])
        .map(|_| ())
        .map_err(|error| error.report())
}

#[test]
fn a_contract_that_can_lock_states_no_entry_value_it_does_not_hold() {
    let owns = format!("owns {RIGHT};");
    for (clauses, value) in [
        ("requires p[0] == 5;", "p[0]"),
        ("requires viewable(p[0..1]); requires p[0] == 5;", "p[0]"),
        ("requires low(p);", "p[0]"),
        ("requires first(p) == 5;", "p[0]"),
        ("requires gv == 5;", "gv"),
        ("requires program::gv == 5;", "gv"),
        ("ensures gv == old(gv);", "gv"),
        ("ensures p[0] == old(p[0]);", "p[0]"),
        ("ensures p[0] == at(function.entry, p[0]);", "p[0]"),
        // One cell held says nothing of its neighbour.
        ("owns p[1..2]; requires p[0] == 5;", "p[0]"),
        // The resource's field `n` is not the parameter `n`.
        ("owns held: kept(p); requires p[n] == 5;", "p[n]"),
        ("owns some(p); requires p[0] == 5;", "p[0]"),
        (
            "requires 0 <= n and n < 3; owns p[0..n]; owns p[n + 1..4]; requires p[1] == 5;",
            "p[1]",
        ),
        (
            "requires 0 <= n; owns p[0..n];
             requires forall (k: int32) { 0 <= k and k <= n implies p[k] == 0 };",
            "p[k]",
        ),
        // The quantified `n` is not the parameter the requirement bounds.
        (
            "requires 0 <= n and n < 4; owns p[0..4]; requires forall (n: int32) { p[n] == 0 };",
            "p[n]",
        ),
        // What the function leaves in `q[0]` bounds no index it had at entry.
        (
            "owns p[0..4]; owns q[0..1]; requires 0 <= q[0] and q[0] < 4;
             ensures old(p)[q[0]] == 0 or 0 == 0;",
            "old(p)[q[0]]",
        ),
        (
            "owns p[0..4]; owns q[0..1]; requires q[0] == 1 implies 0 <= i and i < 4;
             ensures q[0] == 1 implies old(p[i]) == old(p[i]);",
            "p[i]",
        ),
        (
            "owns p[0..4]; owns q[0..1]; requires 0 <= q[0] and q[0] <= 4;
             ensures (0..q[0]).all(|k| { old(p[k]) == old(p[k]) });",
            "p[k]",
        ),
        (
            "owns p[0..4]; owns q[0..1]; requires 0 <= q[0] and q[0] <= 4;
             ensures forall (k: int32) { 0 <= k and k < q[0] implies old(p[k]) == old(p[k]) };",
            "p[k]",
        ),
        // A resource's field at exit is not the field it had at entry.
        (
            "owns held: kept(q); requires held.n <= 1; owns p[0..1];
             ensures 0 <= i and i < held.n implies old(p[i]) == old(p[i]);",
            "p[i]",
        ),
        (
            "owns held: kept(q); requires held.n <= 1; owns p[0..1];
             ensures i < 0 or held.n <= i or old(p[i]) == old(p[i]);",
            "p[i]",
        ),
        (
            "owns held: kept(q); requires held.n <= 1; owns p[0..1];
             ensures (if 0 <= i and i < held.n { old(p[i]) } else { 0 }) == 0 or 0 == 0;",
            "p[i]",
        ),
        // The condition a resource holds memory under is its own.
        (
            "owns flagged(p, i); requires n != 0 implies p[0] == 5;",
            "p[0]",
        ),
        (
            "owns flagged(p, i); requires i == 0 implies p[0] == 5;",
            "p[0]",
        ),
        // An unsigned end may wrap, so less is held than its exact value says.
        ("owns p[0u32..u + 1u32]; requires p[u] == 5;", "p[u]"),
        (
            "owns p[0u32..u + h]; requires u < u + h implies p[u] == 5;",
            "p[u]",
        ),
        (
            "views p[0u32..u + h]; requires u == 1u32 and h == 4294967295u32; requires p[u] == 5;",
            "p[u]",
        ),
        // Bounds that fall one short.
        (
            "requires 0 <= n; owns p[0..n];
             requires forall (k: int32) { 0 <= k and k < n implies p[k] <= p[k + 1] };",
            "p[(k + 1)]",
        ),
        (
            "requires 0 <= n; owns p[0..n];
             requires forall (k: int32) { k < n - 1 implies p[k + 1] == 0 };",
            "p[(k + 1)]",
        ),
        (
            "owns p[0..2]; requires i == 1 or i == 2 implies p[i] == 5;",
            "p[i]",
        ),
        // Ranges may be empty, and may lead back to one another.
        (
            "requires 0 <= n; owns p[0..n]; owns p[n..n]; requires p[5] == 5;",
            "p[5]",
        ),
        (
            "requires 0 <= n and n <= i; owns p[0..n]; owns p[n..i]; owns p[i..n];
             requires p[5] == 5;",
            "p[5]",
        ),
    ] {
        let error = verify(&owns, &[clauses]).expect_err(clauses);
        assert!(
            error.contains(&format!("uses the value `{value}` had at entry")),
            "{clauses}\n{error}"
        );
    }
    // The right can be inside a resource. Without it nothing is shared.
    let clauses = "requires p[0] == 5;";
    for right in ["right(c)", "wrapped(c)"] {
        let error = verify(&format!("owns {right};"), &[clauses]).unwrap_err();
        assert!(error.contains("which can hold a `mutex_use`"), "{error}");
    }
    verify("", &[clauses]).unwrap();
}

#[test]
fn a_contract_that_can_lock_states_the_entry_values_it_holds() {
    let clauses = [
        "owns p[0..1]; requires p[0] == 5; ensures p[0] == old(p[0]);",
        "views p[0..1]; requires low(p); requires first(p) == 5;",
        "owns held: kept(p); requires p[0] == 5;",
        "owns nested(p); requires p[0] == 5;",
        "owns some(p); requires p != 0; requires p[0] == 5;",
        "owns gv; requires gv == 5; owns ga[0..4]; requires ga[1] == 5;",
        // Nothing can change a constant.
        "requires 0 <= i and i < 3; requires tbl[i] == 2;",
        "requires 0 <= n; owns p[0..n];
         requires forall (k: int32) { 0 <= k and k < n implies p[k] == 0 };",
        "requires 1 <= n; owns p[0..n]; requires p[n - 1] == 5;",
        "requires 0 <= n; owns p[0..n]; ensures sum(p, n) == old(sum(p, n));",
        "owns p[0..4]; owns q[0..1]; requires 0 <= q[0] and q[0] <= 4;
         ensures old(sum(p, q[0])) == old(sum(p, q[0]));",
        // Two ranges that meet hold every cell between their outer ends.
        "requires 0 <= n and n <= 4; owns p[0..n]; owns p[n..4];
         requires forall (k: int32) { 0 <= k and k < 4 implies p[k] == 0 };",
        "requires 0 <= i and i < 4; owns s[0..4]; requires s[i].y == 5;",
        "owns c->r; owns *c->r; requires c->r->y == 5;",
        // A guard counts where it is read.
        "owns p[0..4]; requires 0 <= i and i < 4 implies p[i] == 5;",
        "owns p[0..4]; requires i < 0 or 4 <= i or p[i] == 5;",
        "owns p[0..4]; ensures 0 <= i and i < 4 implies p[i] == old(p[i]);",
        "owns p[0..4]; owns q[0..1]; requires 0 <= q[0] and q[0] <= 4;
         ensures forall (k: int32) {
             0 <= k and k < old(q[0]) implies old(p[k]) == old(p[k])
         };",
        "owns held: kept(q); requires held.n <= 1; owns p[0..1];
         ensures 0 <= i and i < old(held.n) implies old(p[i]) == old(p[i]);",
        "owns flagged(p, i); requires i != 0 implies p[0] == 5;",
        "owns flagged(p, i); requires i == 0 or p[0] == 5;",
        // The function's own copy of an argument.
        "requires v.x == 1; ensures v.y == old(v.y);",
        "owns p[0u32..u + 1u32]; requires u + 1u32 <= 4294967295u32; requires p[u] == 5;",
        // Bounds that are one stated comparison, its terms moved.
        "requires 0 <= n; owns p[0..n];
         requires forall (k: int32) { 0 <= k and k < n - 1 implies p[k] <= p[k + 1] };",
        "requires 0 <= n; owns p[0..n];
         requires forall (k: int32) { 0 <= k and k + 1 < n implies p[k] <= p[k + 1] };",
        // Any other bound can be stated.
        "requires 0 <= n; owns p[0..n];
         requires 0 <= i and i < n and defined(n - 1 - i) and 0 <= n - 1 - i and n - 1 - i < n
             implies p[n - 1 - i] == 5;",
        "owns p[0..3]; requires (i == 1 or i == 2) and 0 <= i and i < 3 implies p[i] == 5;",
        // An address, and a value at exit.
        "requires separate(memory(p[0..1]), memory(c->value));",
        "requires &p[1] != q;",
    ];
    verify(&format!("owns {RIGHT};"), &clauses).unwrap();
}

/// `result` is one value, whichever state it indexes.
#[test]
fn a_contract_that_can_lock_indexes_entry_values_by_its_result() {
    let c = "#include <pthread.h>
        int f(pthread_mutex_t *m, int *p, int result) { return 0; }";
    let verify = |bound: &str| {
        let click = format!(
            "target \"x86_64-unknown-linux-gnu\"; runtime \"modeled-pthread\";
             verifying \"m.c\";
             int32 f(pthread_mutex_t *m, int32* p, int32 result) {{
                 owns mutex_use(m); owns p[0..4];
                 ensures 0 <= {bound} and {bound} < 4 implies old(p)[result] == p[result];
             }}"
        );
        verify_c_sources(&click, &[("m.c", c)])
            .map(|_| ())
            .map_err(|error| error.report())
    };
    verify("result").unwrap();
    // The parameter of that name is another value.
    let error = verify("program::result").unwrap_err();
    assert!(error.contains("had at entry"), "{error}");
}
