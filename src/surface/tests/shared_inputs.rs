//! Synchronous calls share the right to use a resource at an atomic
//! operation. There is no thread runtime or special bit resource here.
use super::*;

const C: &str = include_str!("../../../design/atomic-exchange/pulse.c");
const SHARED: &str = include_str!("../../../design/atomic-exchange/shared.click");
const EXCLUSIVE: &str = include_str!("../../../design/atomic-exchange/exclusive.click");

#[track_caller]
fn accepts(program: &str, proof: &str) {
    verify_c_sources(proof, &[("pulse.c", program)])
        .unwrap_or_else(|error| panic!("{error}\n{proof}"));
}

#[track_caller]
fn refuses(program: &str, proof: &str, message: &str) {
    let error = verify_c_sources(proof, &[("pulse.c", program)])
        .expect_err("unexpectedly proved the contract");
    assert!(error.message().contains(message), "{error}\n{proof}");
}

#[test]
fn owner_lends_to_helper_which_relends_the_same_input() {
    accepts(C, SHARED);
    let assumptions = c_external_dependencies(SHARED, &[("pulse.c", C)]).unwrap();
    for name in ["exchange_bit", "pulse", "direct_pulse", "interrupted"] {
        assert_eq!(assumptions[name], ["atomic_exchange"]);
    }
    accepts(C, EXCLUSIVE);
    accepts(
        C,
        include_str!("../../../design/atomic-exchange/range.click"),
    );
    accepts(
        C,
        include_str!("../../../design/atomic-exchange/slot.click"),
    );
}

fn direct(proof: &str) -> String {
    let header = proof.split_once("int32 exchange_bit(").unwrap().0;
    let body = proof
        .split_once("int32 direct_pulse(")
        .unwrap()
        .1
        .split_once("int32 interrupted(")
        .unwrap()
        .0;
    format!("{header}int32 direct_pulse({body}")
}

#[test]
fn fresh_shared_openings_expand_and_replay() {
    let source = direct(SHARED);
    let inputs = &[("pulse.c", C)];
    let expanded = expand_function_proof_source(&source, inputs, "direct_pulse").unwrap();
    assert_eq!(expanded.matches("with(b)").count(), 2, "{expanded}");
    without_implicit_solve(|| verify_c_sources(&expanded, inputs))
        .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[test]
fn exclusive_can_restore_after_an_intermediate_non_bit() {
    let program = C.replace("atomic_exchange(p, 1)", "atomic_exchange(p, 2)");
    let source = direct(EXCLUSIVE).replace("result == 1", "result == 2");
    accepts(&program, &source);
}

#[test]
fn shared_predicate_and_binder_names_come_from_the_client() {
    let program = C
        .replace("atomic_exchange(p, 1)", "atomic_exchange(p, 9)")
        .replace("atomic_exchange(p, 0)", "atomic_exchange(p, 7)");
    let source = direct(SHARED)
        .replace("== 1", "== 9")
        .replace("== 0", "== 7")
        .replace("bit(", "choice(")
        .replace("as b;", "as selected;")
        .replace("with(b)", "with(selected)")
        .replace("b.c", "selected.c");
    accepts(&program, &source);
}

fn single() -> &'static str {
    SHARED.split_once("int32 pulse(").unwrap().0
}

#[test]
fn shared_input_is_not_a_stable_observation() {
    for clause in [
        "requires b.c.value == 1;",
        "ensures b.c.value == v;",
        "ensures old(b.c.value) == result;",
    ] {
        let source = single().replace("    requires", &format!("    {clause}\n    requires"));
        refuses(C, &source, "cannot read fields of shared input");
    }
    let read = "have b.c.value == 0 or b.c.value == 1;";
    for at in ["with(b) {", "step();"] {
        let source = single().replace(at, &format!("{read}\n    {at}"));
        refuses(
            C,
            &source,
            "a model field of a resource instance the state does not hold",
        );
    }
}

#[test]
fn ordinary_unfold_and_empty_or_nested_openings_are_refused() {
    let explicit = single()
        .replace("with(b) {", "let { c: a } = unfold(b);")
        .replace("c: b.c", "c: a")
        .replace(
            "    }\n    step();",
            "    let b = fold(bit(p), { c: a });\n    step();",
        );
    refuses(C, &explicit, "use `with` around one atomic call");
    refuses(
        C,
        &single().replace("with(b) {", "with(b) {}\n    with(b) {"),
        "a shared opening must contain one atomic call",
    );
    refuses(
        C,
        &single().replace("with(b) {", "with(b) {\n        with(b) {}"),
        "requires a held instance",
    );
}

#[test]
fn exclusive_contract_does_not_grant_atomicity() {
    let lookalike = C
        .replacen(
            "int exchange_bit(",
            "int also_exchange(atomic_int *p, int v);\nint exchange_bit(",
            1,
        )
        .replace("atomic_exchange(", "also_exchange(");
    let source = single().replace("atomic_exchange", "also_exchange").replace("resource bit",
        "extern int32 also_exchange(atomic_int* p, int32 v) {\n    owns c: atomic_cell(p);\n    ensures result == old(c.value);\n    ensures c.value == v;\n}\nresource bit");
    refuses(&lookalike, &source, "no atomic guarantee");
    refuses(
        &lookalike,
        &source.replace(
            "owns c: atomic_cell(p);\n    ensures",
            "owns c: atomic_cell(p);\n    atomic c;\n    ensures",
        ),
        "only in a bundled library interface",
    );
    let declaration = C.replace("#include <stdatomic.h>",
        "typedef union __click_atomic_int { char __size[4]; int __align; } atomic_int;\nint atomic_exchange(atomic_int *p, int v);");
    refuses(
        &declaration,
        single(),
        "requires Click's built-in `<stdatomic.h>`",
    );
}

#[test]
fn neither_an_address_nor_a_share_grants_plain_writes() {
    let missing = r#"target "x86_64-unknown-linux-gnu";
verifying "pulse.c";
int32 exchange_bit(atomic_int* p, int32 v) { ensures result == v; }"#;
    refuses(C, missing, "unbound instance binder");
    let alias = C
        .replacen(
            "int v) {",
            "int v, atomic_int *q) {\n    *((int*)q) = 2;",
            1,
        )
        .replace("exchange_bit(p, 0)", "exchange_bit(p, 0, p)")
        .replace("exchange_bit(p, 1)", "exchange_bit(p, 1, p)");
    let source = single()
        .replace("int32 v)", "int32 v, atomic_int* q)")
        .replace("with(b) {", "step();\n    with(b) {");
    refuses(&alias, &source, "missing resource fact `owns *q`");
}

#[test]
fn named_child_memory_is_part_of_the_entry_partition() {
    refuses(
        C,
        &single().replace(
            "    requires",
            "    views (p as (uint8*))[0..4];\n    requires",
        ),
        "`views` clause overlaps",
    );
    for clause in [
        "owns copy: bit(p);",
        "owns copy: atomic_cell(p);",
        "shares bit(p) as other;",
        "owns (p as (uint8*))[1..3];",
    ] {
        let proof = single().replace("    requires", &format!("    {clause}\n    requires"));
        refuses(C, &proof, "overlapping owned memory resource facts");
    }
    let proof = single().replace("shares bit(p) as b;", "owns b: bit(p); owns copy: bit(p);");
    refuses(C, &proof, "overlapping owned memory resource facts");
}

#[test]
fn a_shared_child_excludes_aliases_but_preserves_a_separate_frame() {
    let program = C
        .split_once("int pulse(")
        .unwrap()
        .0
        .replace("int v)", "int v, int *q)");
    let proof = single().replace("int32 v)", "int32 v, int32* q)").replace(
        "    requires",
        "    owns *q;\n    ensures *q == old(*q);\n    requires",
    );
    accepts(&program, &proof);
    refuses(
        &program,
        &proof.replace(
            "    owns *q;",
            "    requires q == (p as (int32*));\n    owns *q;",
        ),
        "overlapping owned memory resource facts",
    );
}

#[test]
fn a_shared_opening_covers_only_one_exchange_on_the_selected_cell() {
    let both = direct(SHARED).replace("    }\n    with(b) {\n", "");
    refuses(C, &both, "only one atomic call");
    let program = C
        .split_once("int pulse(")
        .unwrap()
        .0
        .replace("int v)", "int v, atomic_int *q)")
        .replace("exchange(p,", "exchange(q,");
    let proof = single()
        .replace("int32 v)", "int32 v, atomic_int* q)")
        .replace(
            "    requires",
            "    owns other: atomic_cell(q);\n    requires",
        )
        .replace("c: b.c", "c: other");
    refuses(&program, &proof, "must use the opened invariant's cell");
    refuses(
        C,
        &direct(SHARED).replace("result == 0 or result == 1", "result == 0"),
        "ensures result == 0",
    );
}

const SPIN_C: &str = include_str!("../../../design/spinlock/spin.c");
const SPIN: &str = include_str!("../../../design/spinlock/spin.click");
const LOOP_SHARE: &str = "        shares spin(p) as s;";

#[test]
fn retry_loop_expands_and_replays_with_the_same_loan() {
    let inputs = &[("spin.c", SPIN_C)];
    let expanded = expand_function_proof_source(SPIN, inputs, "lock").unwrap();
    assert!(expanded.contains(LOOP_SHARE), "{expanded}");
    let start = expanded.find("void lock(").unwrap();
    let end = expanded.find("void unlock(").unwrap();
    assert!(expanded[start..end].contains("step(try_lock, { s: s })"));
    verify_c_sources(&expanded, inputs).unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[test]
fn loop_share_requires_the_enclosing_loan() {
    let proof = SPIN.replace("spin.c", "pulse.c");
    for (clause, message) in [
        (
            "        shares spin(p) as missing;",
            "requires an enclosing shared input",
        ),
        (
            "        shares atomic_cell(p) as s;",
            "must carry the enclosing shared input",
        ),
        (
            "        owns s: spin(p);",
            "a shared input cannot supply an exclusive resource",
        ),
        (
            "        shares spin(p) as s;\n        shares spin(p) as s;",
            "duplicate loop resource binder",
        ),
    ] {
        refuses(SPIN_C, &proof.replace(LOOP_SHARE, clause), message);
    }
    refuses(
        SPIN_C,
        &proof.replace(
            "    shares spin(p) as s;\n    produces permit(p);",
            "    owns s: spin(p);\n    produces permit(p);",
        ),
        "must carry the enclosing shared input",
    );
}

#[test]
fn a_loop_cannot_select_another_shared_cell() {
    let program = SPIN_C.replace(
        "void lock(atomic_int *p)",
        "void lock(atomic_int *p, atomic_int *q)",
    );
    let proof = SPIN
        .replace("spin.c", "pulse.c")
        .replace(
            "void lock(atomic_int* p) diverges {",
            "void lock(atomic_int* p, atomic_int* q) diverges {\n    shares spin(q) as other;",
        )
        .replace(LOOP_SHARE, "        shares spin(q) as s;");
    refuses(&program, &proof, "cannot rebind a shared input");
}
