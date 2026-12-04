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
        samples.iter().all(|work| *work <= samples[0] + samples[0] / 4),
        "composition read unrelated bounds: {samples:?}"
    );
    eprintln!("composed chain beside unrelated bounds work: {samples:?}");
}
