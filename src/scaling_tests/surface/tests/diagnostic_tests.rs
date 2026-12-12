// Scaling tests of `src/surface/tests/diagnostic_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

#[cfg(not(feature = "fast-gate"))]
use super::*;

#[test]
fn loop_back_edge_prepares_written_invariants_once_and_closes_by_exact_facts() {
    use crate::instrumentation::{IMPLICIT_LOOP_CLOSER_TACTIC, VerificationEvent, collect};

    let c_source = "int once(int i, int x) { while (i != 0) i = 0; return i; }";
    let proof = r#"
verifying "once.c";
int32 once(int32 i, int32 x) {
    requires i >= 0;
    ensures result == 0;
} by {
    loop {
        decreases i;
        invariant i >= 0;
        initialize by { close(); }
        maintain by {
            step();
            have i >= 0 by { close(); }
        }
    }
    step();
    close();
}
"#;
    let work = [2, 16, 64].map(|size| {
        let ambient = (1..=size)
            .map(|value| format!("    requires x != {value};\n"))
            .collect::<String>();
        let proof = proof.replace("    ensures", &format!("{ambient}    ensures"));
        let (verified, events) =
            collect(|| crate::surface::verify_c_sources(&proof, &[("once.c", c_source)]));
        verified.unwrap();
        let claim_once_contract = crate::surface::claim_labels::claim(&proof, &[("once.c", c_source)], "ensures result == 0;");
        let back_edge = events
            .iter()
            .skip_while(|event| {
                !matches!(event, VerificationEvent::TacticStarted(tactic)
                    if tactic.tactic_name == IMPLICIT_LOOP_CLOSER_TACTIC && tactic.claim == claim_once_contract)
            })
            .take_while(|event| {
                !matches!(event, VerificationEvent::TacticFinished { tactic, .. }
                    if tactic.tactic_name == IMPLICIT_LOOP_CLOSER_TACTIC)
            });
        let operations = back_edge
            .filter_map(|event| match event {
                VerificationEvent::OperationFinished { name, work, .. } => {
                    Some((name.as_str(), *work))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for name in [
            "invariant bundle: rebind resources",
            "invariant obligations: lower declaration",
            "close invariants: exact facts",
        ] {
            assert_eq!(
                operations.iter().filter(|(label, _)| *label == name).count(),
                1,
                "{name} at {size}: {operations:?}"
            );
        }
        assert!(!operations.iter().any(|(name, _)| *name == "close invariants: member planning"));
        operations.iter().find(|(name, _)| *name == "close invariants: exact facts").unwrap().1
    });
    assert_eq!(work, [work[0]; 3]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: growing generated loop-bundle expansion and checked work"]
fn wide_loop_invariant_bundle_expansion_work_scales_with_members() {
    // Warm the session's one-time work (prelude, theorem and library
    // tables) outside the samples. Without it the first sample carried that
    // work and measured more than the larger ones, e.g. 925531 units at 32
    // members against 626298 at 48 in the 2026-12-03 nightly.
    {
        let (source, proof) = wide_loop_invariant_fixture(8);
        let sources = [("bundle.c", source.as_str())];
        crate::surface::expand_c_claim_source_by_label(
            &proof,
            &sources,
            &crate::surface::claim_labels::claim(
                &proof,
                &sources,
                "void run(int32 total) { requires 0 <= total; requires total <= 1000; ensures 0 <= total; } ‸by",
            ),
        )
        .unwrap();
    }
    let mut samples = Vec::new();
    for size in [32, 48, 64] {
        let (source, proof) = wide_loop_invariant_fixture(size);
        let sources = [("bundle.c", source.as_str())];
        // Expansion constructs a checked proof of the original claim. Retain
        // the independent cold check of its output below without first running
        // the same original claim a second time.
        let (expanded, work) = crate::instrumentation::measure_deterministic_work(|| {
            eprintln!("wide loop bundle size {size}: expand");
            crate::surface::expand_c_claim_source_by_label(
                &proof,
                &sources,
                &crate::surface::claim_labels::claim(
                    &proof,
                    &sources,
                    "void run(int32 total) { requires 0 <= total; requires total <= 1000; ensures 0 <= total; } ‸by",
                ),
            )
        });
        let expanded = expanded.unwrap();
        eprintln!("wide loop bundle size {size}: recheck ({work} units)");
        verify_c_sources(&expanded, &sources).unwrap();
        assert!(work > 0);
        samples.push((size, work));
    }
    // Bound the change in growth between the equally spaced samples, which
    // depends on neither the fixed cost nor the cost per member. For work
    // B + k*N + a*N^2 it is 2*a*16^2, so the bound is what an added
    // 16*N^2 scan contributes on its own: anything worse than 16*N^2 fails.
    // An endpoint ratio such as work(64) <= 10/7 * work(32) also depends on
    // B and failed when an expansion became cheaper by a fixed amount.
    // The work is not strictly linear today: its change in growth is about
    // 5k units (about 10*N^2), from the loop closer's member planning. It was
    // about 11k before loop entry joins stopped adding each declaration's
    // whole guarded entry judgment, which lists every earlier declaration.
    let change_in_growth = |work: &[(usize, usize)]| {
        let [(_, small), (_, middle), (_, large)] = work else {
            unreachable!("three samples")
        };
        (*large as isize - *middle as isize) - (*middle as isize - *small as isize)
    };
    let quadratic_term = |size: usize| 16 * size * size;
    let allowed =
        (quadratic_term(64) + quadratic_term(32)) as isize - 2 * quadratic_term(48) as isize;
    let bounded = |work: &[(usize, usize)]| change_in_growth(work) < allowed;
    assert!(
        bounded(&samples),
        "wide-bundle work grew too quickly: {samples:?} (change in growth {}, allowed {allowed})",
        change_in_growth(&samples)
    );
    // The old observed curve was 152088/211960/507978 at 32/64/128.
    // Forty additional units per squared member made its original guard
    // fail. Stay sensitive to a smaller, 16*N^2 added scan here. This
    // check relies on the measured work not growing more slowly than
    // linear (a change in growth of at least zero).
    let quadratic = samples
        .iter()
        .map(|&(size, work)| (size, work + quadratic_term(size)))
        .collect::<Vec<_>>();
    assert!(
        !bounded(&quadratic),
        "the smaller grid must detect an added 16*N^2 scan: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: arena free loop closure work regression"]
fn expanded_arena_loop_reuses_published_invariant_facts() {
    use crate::instrumentation::{VerificationEvent, collect};
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/arena/arena_cells.click");
    let (_, project, input) = crate::cli::load_sidecar_inputs(&path, None).unwrap();
    let (result, events) = collect(|| {
        crate::surface::verify_project_functions(
            &project,
            &input.program_inputs(),
            ["arena_free".to_string()],
        )
    });
    result.unwrap();
    let work: usize = events
        .iter()
        .filter_map(|event| match event {
            VerificationEvent::OperationFinished { name, work, .. }
                if name == "close invariants: members" =>
            {
                Some(*work)
            }
            _ => None,
        })
        .sum();
    // Reconstructing the already-published members cost 223,506 units;
    // checking availability first costs 174,675. Keep this outside the
    // fast gate: the small fixture there covers expansion and rejection.
    assert!(
        work > 0 && work <= 180_000,
        "redundant invariant reconstruction: {work}"
    );
}
