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
/// sums it with one `add_le`, so a chain of bounds costs a constant per link.
/// The difference-form emitter rewrote every premise and every sum through
/// `x - y <= 0`: measured 2026-12-04, `deduce` cost 182,487 units at one link
/// and 602,521 at eight, and the two-bound `lower`/`upper` repros of a loop
/// back edge's `i = i + 1` cost 170,617 and 273,807. Summed in written order,
/// they cost about 121,000 and 362,000, and 112,000 and 171,000.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: signed bound chains up to sixteen links"]
fn a_signed_bound_chain_certificate_costs_a_constant_per_link() {
    let two_bounds = |goal: &str| {
        format!(
            "theorem bound(a: int32, n: int32) {{\n    requires 0 <= a;\n    requires a < n;\n    requires n <= 1;\n    ensures {goal} by {{ deduce(0 <= a, a < n, n <= 1); }}\n}}\n"
        )
    };
    for (goal, limit) in [
        ("0 <= to_integer(a + 1)", 120_000),
        ("to_integer(a + 1) <= to_integer(n)", 190_000),
    ] {
        let work = deduce_work(&two_bounds(goal));
        assert!(work <= limit, "`{goal}` cost {work} units");
    }
    let samples =
        [1usize, 2, 4, 8, 16].map(|links| (links, deduce_work(&signed_bound_chain(links))));
    for &(links, work) in &samples {
        assert!(
            work <= SIGNED_BOUND_CONSTANT + SIGNED_BOUND_PER_LINK * links,
            "a {links}-link chain cost {work} units: {samples:?}"
        );
    }
    // Linear growth: a link past the eighth costs at most twice a link
    // before it.
    let per_link = |from: usize, to: usize| {
        (samples[to].1.saturating_sub(samples[from].1)) / (samples[to].0 - samples[from].0)
    };
    assert!(
        per_link(3, 4) <= 2 * per_link(0, 3),
        "chain links grew superlinearly: {samples:?}"
    );
}

const SIGNED_BOUND_CONSTANT: usize = 100_000;
const SIGNED_BOUND_PER_LINK: usize = 40_000;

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
