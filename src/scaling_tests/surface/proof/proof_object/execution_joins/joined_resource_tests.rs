use crate::instrumentation::{VerificationEvent, collect};

/// The work of a proof's `if`, `unfold` and `fold` tactics, with `joins`
/// proof `if`s in a row beside `owners` cells. Each arm opens and closes one
/// cell, so each join commits a two-step resource change to its parent. The
/// final write needs a proven equality to find its owner after the joins.
fn join_work(joins: usize, owners: usize) -> usize {
    let list = |item: fn(usize) -> String| (0..owners).map(item).collect::<String>();
    let c = format!(
        "void f(int32* p, int32* q, int32 n{}) {{ *p = 1; }}",
        list(|i| format!(", int32* u{i}")),
    );
    let arm = "unfold(cell(u0)); fold(cell(u0));";
    let proof = format!(
        r#"verifying "joins.c";
        resource cell(o: int32*) {{ owns *o; }}
        void f(int32* p, int32* q, int32 n{}) {{
            owns *q;
            {}
            requires p == q;
            ensures *p == 1;
        }} by {{
            {}
            step();
            step();
            close();
        }}"#,
        list(|i| format!(", int32* u{i}")),
        list(|i| format!("owns cell(u{i});\n")),
        format!("if n == 0 {{ {arm} }} else {{ {arm} }}\n").repeat(joins),
    );
    let (result, events) = collect(|| crate::surface::verify_c_sources(&proof, &[("joins.c", &c)]));
    result.unwrap_or_else(|error| panic!("{joins} joins: {}", error.message()));
    events
        .into_iter()
        .filter_map(|event| match event {
            VerificationEvent::TacticFinished { tactic, work, .. }
                if ["if", "unfold", "fold"].contains(&tactic.tactic_name.as_str()) =>
            {
                Some(work)
            }
            _ => None,
        })
        .sum()
}

/// A join gives its parent only the resources its arms changed. Two more
/// joins cost the same beside any number of unrelated owners, and at any
/// number of earlier joins.
#[test]
fn joined_resource_changes_ignore_unrelated_owners_and_earlier_joins() {
    let two_more = |joins, owners| join_work(joins + 2, owners) - join_work(joins, owners);
    let beside_owners = [2, 8, 32].map(|owners| two_more(2, owners));
    let after_joins = [2, 8, 32].map(|joins| two_more(joins, 2));
    assert!(beside_owners[0] > 0, "the joins must be measured");
    for samples in [beside_owners, after_joins] {
        assert!(
            samples
                .iter()
                .all(|work| *work <= samples[0] + samples[0] / 4),
            "beside 2, 8, 32 owners: {beside_owners:?}; after 2, 8, 32 joins: {after_joins:?}"
        );
    }
}
