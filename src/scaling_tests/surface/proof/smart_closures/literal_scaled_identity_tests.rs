// Scaling coverage for literal-coefficient Integer identities, which
// `close()`'s computed leaf decides without search.

/// The identity is decided from the goal alone: no smart search runs, and the
/// simple `close()` does no more work as unrelated parameters and facts grow.
/// One theorem per size, in one source, so the library is set up once.
#[test]
fn literal_scaled_identity_closes_simply_beside_unrelated_facts() {
    let sizes = [0usize, 8, 32];
    let source = sizes
        .iter()
        .map(|size| {
            let parameters = (0..*size)
                .map(|index| format!(", u{index}: Integer"))
                .collect::<String>();
            let unrelated = (0..*size)
                .map(|index| format!("    requires 3826 * u{index} <= {index} * (u{index} + 1);\n"))
                .collect::<String>();
            format!(
                "theorem literal_scaled_{size}(a: Integer, b: Integer{parameters}) {{
{unrelated}    ensures 3826 * (a - b) + 3826 == (a - b + 1) * 3826 by close();
}}
"
            )
        })
        .collect::<String>();
    let (result, work) = crate::instrumentation::collect_tactic_work(|| {
        crate::surface::verify_click_theorems(&source)
    });
    result.unwrap();
    let closes = work
        .iter()
        .filter(|sample| sample.tactic.tactic_name == "close")
        .collect::<Vec<_>>();
    assert!(
        closes.iter().all(|sample| sample.tactic.class == "simple"),
        "a literal-scaled identity searched: {:?}",
        closes
            .iter()
            .map(|sample| (sample.tactic.class.as_str(), sample.work))
            .collect::<Vec<_>>()
    );
    let samples = closes.iter().map(|sample| sample.work).collect::<Vec<_>>();
    assert_eq!(samples.len(), sizes.len(), "{samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "unrelated facts grew the literal-scaled identity's check at sizes {sizes:?}: {samples:?}"
    );
}
