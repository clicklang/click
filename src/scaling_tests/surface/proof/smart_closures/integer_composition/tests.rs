// Scaling regressions for ordinary Integer composition: source DAG sharing
// and fixed explicit operations beside growing related/unrelated contexts.

#[test]
fn integer_composition_shared_nodes_have_polynomial_output_and_checking_work() {
    let samples = [2, 4, 8].map(|depth| shared_plan(depth, 0, false));
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= 6 * pair[0].0,
            "shared checking expanded a tree: {samples:?}"
        );
        assert!(
            pair[1].1 <= 6 * pair[0].1,
            "shared proof text expanded a tree: {samples:?}"
        );
        assert!(
            pair[1].2 <= 3 * pair[0].2,
            "each node must be emitted once: {samples:?}"
        );
    }
}

/// A plan that adds a node to itself k times proves `2^k * x <= 2^k * y`. In
/// written order each sum spelled its shared input once per use, so the text
/// and its checking doubled with every level. A sum that outgrows twice its
/// form's spelling is now restated once, so each level adds one restatement:
/// the text grows by a constant per level, and the checking by a constant
/// plus the digits of that level's coefficient, which its restated claim must
/// spell. Measured 2026-12-04: about 24,000 characters per level, and work
/// between 7,400 and 9,900 units per written node or coefficient digit at
/// depths 4 to 32.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: doubling plans up to depth 32 take about 9s"]
fn doubling_plan_text_and_checking_stay_linear_in_written_claims() {
    let depths = [4usize, 8, 16, 32];
    let samples = depths.map(|depth| shared_plan(depth, 0, false));
    // The plan's nodes and the decimal digits of their coefficients.
    let written = depths.map(|depth| {
        (0..=depth)
            .map(|level| 1 + (num_bigint::BigInt::from(1u8) << level).to_string().len())
            .sum::<usize>()
    });
    let per_written = |index: usize| samples[index].0 as f64 / written[index] as f64;
    for index in 1..depths.len() {
        assert!(
            per_written(index) <= 1.25 * per_written(0),
            "checking grew faster than the written claims: {samples:?} for {written:?}"
        );
    }
    let per_level = |index: usize| {
        (samples[index].1 - samples[index - 1].1) as f64
            / (depths[index] - depths[index - 1]) as f64
    };
    for index in 2..depths.len() {
        assert!(
            per_level(index) <= 1.25 * per_level(1),
            "proof text per level grew: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: six context controls take 1.2s in parallel"]
fn integer_composition_checking_ignores_growing_related_and_unrelated_contexts() {
    for related in [false, true] {
        let samples = [4, 16, 64].map(|size| shared_plan(1, size, related).0);
        assert!(
            samples.iter().all(|work| *work <= 2 * samples[0]),
            "composition scanned facts (related={related}): {samples:?}"
        );
    }
}

/// Deterministic smart work of the `deduce` proving `source`'s only claim.
fn deduce_work(source: &str) -> usize {
    let (verified, samples) = crate::instrumentation::collect_tactic_work(|| {
        crate::surface::verify_c_sources(source, &[])
    });
    verified.unwrap_or_else(|error| panic!("{}\n{source}", error.message()));
    samples
        .iter()
        .filter(|sample| sample.tactic.class == "smart")
        .map(|sample| sample.work)
        .sum()
}

/// `0 <= a0 < a1 < ... < ak <= 1000` gives `0 <= to_integer(a0 + 1)`.
fn signed_bound_chain(links: usize) -> String {
    let parameters = (0..=links)
        .map(|index| format!("a{index}: int32"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut premises = vec!["0 <= a0".to_string()];
    premises.extend((0..links).map(|index| format!("a{index} < a{}", index + 1)));
    premises.push(format!("a{links} <= 1000"));
    let requires = premises
        .iter()
        .map(|premise| format!("    requires {premise};\n"))
        .collect::<String>();
    format!(
        "theorem chain({parameters}) {{\n{requires}    ensures 0 <= to_integer(a0 + 1) by {{ deduce({}); }}\n}}\n",
        premises.join(", ")
    )
}

/// A signed bound's certificate keeps each premise in its written order and
/// sums it with one `add_le`, and the signed-interval plan reads the one bound
/// an `x + c` operand needs through one premise link, so a chain of bounds
/// costs the same at every length. Measured 2026-12-04: the difference-form
/// emitter cost 182,487 units at one link and 602,521 at eight; written-order
/// sums brought that to about 121,000 and 362,000 (582,000 at sixteen),
/// because the plan derived the operand's tightest bound through the whole
/// chain. Reading the one needed bound, every chain costs about 108,000 to
/// 133,000, and the two-bound `lower`/`upper` repros of a loop back edge's
/// `i = i + 1` cost about 102,000 and 96,000.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: signed bound chains up to sixteen links"]
fn a_signed_bound_chain_certificate_costs_the_same_at_every_length() {
    let two_bounds = |goal: &str| {
        format!(
            "theorem bound(a: int32, n: int32) {{\n    requires 0 <= a;\n    requires a < n;\n    requires n <= 1;\n    ensures {goal} by {{ deduce(0 <= a, a < n, n <= 1); }}\n}}\n"
        )
    };
    for (goal, limit) in [
        ("0 <= to_integer(a + 1)", 115_000),
        ("to_integer(a + 1) <= to_integer(n)", 110_000),
    ] {
        let work = deduce_work(&two_bounds(goal));
        assert!(work <= limit, "`{goal}` cost {work} units");
    }
    let samples =
        [1usize, 2, 4, 8, 16].map(|links| (links, deduce_work(&signed_bound_chain(links))));
    for &(links, work) in &samples {
        assert!(
            work <= SIGNED_BOUND_CHAIN,
            "a {links}-link chain cost {work} units: {samples:?}"
        );
    }
}

const SIGNED_BOUND_CHAIN: usize = 150_000;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: three chain compositions take 1.2s"]
fn integer_composition_work_is_linear_in_a_composed_chain() {
    // A premise side `x1 + 1` is spelled by its parts, so it cancels
    // against `x1`: each node is spelled by its own claim, never by the
    // sides composed before it, and each node costs the same.
    let samples = [3, 6, 12].map(|links| chain_plan(links, 0));
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= 5 * pair[0].0 / 2,
            "a node's spelling grew with the chain: {samples:?}"
        );
        assert!(
            pair[1].1 <= 5 * pair[0].1 / 2,
            "a node's proof grew with the chain: {samples:?}"
        );
    }
    eprintln!("composed chain work and proof length: {samples:?}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: three chain compositions take 1.0s"]
fn integer_composition_chain_work_ignores_unrelated_bounds() {
    let samples = [0, 16, 64].map(|ambient| chain_plan(4, ambient).0);
    assert!(
        samples
            .iter()
            .all(|work| *work <= samples[0] + samples[0] / 4),
        "composition read unrelated bounds: {samples:?}"
    );
    eprintln!("composed chain beside unrelated bounds work: {samples:?}");
}

/// A plain chain needs only one application of transitivity per join.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 1.08s in the parallel gate"]
fn integer_composition_uses_one_transitivity_per_shared_endpoint() {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    for links in [2, 3, 4] {
        let args = (0..=links)
            .map(|i| format!("x{i}: Integer"))
            .collect::<Vec<_>>();
        let bounds = (0..links)
            .map(|i| format!("x{i} <= x{}", i + 1))
            .collect::<Vec<_>>();
        let source = format!(
            "theorem chain({}) {{ requires {}; ensures x0 <= x{links} by {{ deduce({}); }} }}",
            args.join(", "),
            bounds.join("; requires "),
            bounds.join(", ")
        );
        let label = crate::surface::claim_labels::claim(&source, &[], "ensures x0 <=");
        let expanded = expand_c_claim_source_by_label(&source, &[], &label).unwrap();
        assert_eq!(
            expanded.matches("integer::le_trans(").count(),
            links - 1,
            "{expanded}"
        );
        assert!(!expanded.contains("integer::le_rearrange"), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }
}
