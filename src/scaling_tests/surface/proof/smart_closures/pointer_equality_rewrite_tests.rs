// Scaling coverage for `deduce` closing a read through one side of a cited
// pointer equality after a store through the other side.

/// A store through `id`, then `deduce(parent == id)` for the read through
/// `parent`. `unrelated` owned cells are written before and after that store,
/// and as many unrelated equalities are required. Returns the work of the
/// `have` proved by `proof`, and its outcome.
fn aliased_store_read_work(unrelated: usize, proof: &str) -> (Result<(), String>, usize) {
    use crate::instrumentation::{VerificationEvent, collect};

    let other_parameters = (0..unrelated)
        .map(|index| format!(", struct node *o{index}, uint64 k{index}"))
        .collect::<String>();
    let c_parameters = (0..unrelated)
        .map(|index| format!(", struct node *o{index}, unsigned long k{index}"))
        .collect::<String>();
    let before = (0..unrelated)
        .map(|index| format!("    o{index}->pc = {index};\n"))
        .collect::<String>();
    let after = (0..unrelated)
        .map(|index| format!("    o{index}->pc = k{index};\n"))
        .collect::<String>();
    let c_source = format!(
        "struct node {{ unsigned long pc; }};\n\
         void put(struct node *parent, struct node *id, unsigned long v{c_parameters}) {{\n\
         {before}    id->pc = v;\n{after}}}\n"
    );
    let owned = (0..unrelated)
        .map(|index| format!("    owns o{index}->pc;\n    requires k{index} == {index}u64;\n"))
        .collect::<String>();
    let steps = "    step();\n".repeat(2 * unrelated + 1);
    let click_source = format!(
        r#"verifying "probe.c";
void put(struct node *parent, struct node *id, uint64 v{other_parameters}) {{
    owns id->pc;
{owned}    requires parent == id;
    ensures 1 == 1;
}} by {{
{steps}    have {proof};
    step_until(function.exit);
    close();
}}
"#
    );
    let (verified, events) =
        collect(|| crate::surface::verify_c_sources(&click_source, &[("probe.c", &c_source)]));
    let have_work = events
        .iter()
        .filter_map(|event| match event {
            VerificationEvent::TacticFinished { tactic, work, .. }
                if tactic.tactic_name == "have" =>
            {
                Some(*work)
            }
            _ => None,
        })
        .max()
        .unwrap_or(0);
    (
        verified
            .map(|_| ())
            .map_err(|error| error.message().to_string()),
        have_work,
    )
}

const DEDUCE: &str = "parent->pc == v by deduce(parent == id)";
const EXPANDED: &str = "parent->pc == v by { rewrite(parent, id); close(); }";
const CITED_ONLY: &str = "parent == id by deduce(parent == id)";

#[test]
fn a_cited_pointer_equality_reads_an_aliased_store_without_scanning_unrelated_state() {
    let sizes = [2, 8, 32];
    let samples = sizes.map(|size| {
        let work = |proof| {
            let (result, work) = aliased_store_read_work(size, proof);
            result.unwrap_or_else(|error| panic!("size {size}, `{proof}`: {error}"));
            work
        };
        (work(DEDUCE), work(EXPANDED), work(CITED_ONLY))
    });
    // `deduce` cites its premise and then runs the checked steps its
    // expansion writes; both are measured on their own. What remains is the
    // strategy's search, which reads only the cited equality: unrelated
    // cells, stores and facts add nothing to it.
    let search = samples.map(|(deduce, expanded, cited)| deduce.saturating_sub(expanded + cited));
    assert!(
        search.iter().all(|&work| work <= search[0] + 64),
        "search work at {sizes:?}: {search:?}; (deduce, expanded, cited-only): {samples:?}"
    );
}
