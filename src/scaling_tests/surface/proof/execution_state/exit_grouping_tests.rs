// Scaling tests of `src/surface/proof/execution_state.rs`: deterministic work measured at several
// input sizes. Included into its `exit_grouping_scaling_tests` module; see
// "Scaling tests" in `docs/internals/testing.md`.

use super::*;

/// One exit leaves every arm of a wide `cases` but the last, whose outcome
/// splits again. Placing each exit reads the halvings above its arm, not
/// every other arm.
#[test]
fn placing_the_exits_of_a_wide_split_does_not_scan_the_arms_per_exit() {
    let fact = |index: usize| SyntaxProposition::PredicateCall {
        name: format!("p{index}"),
        arguments: vec![].into(),
    };
    fn route(arm: usize, start: usize, end: usize, choices: &mut Vec<bool>) {
        if end - start > 1 {
            let middle = start + (end - start) / 2;
            choices.push(arm < middle);
            if arm < middle {
                route(arm, start, middle, choices);
            } else {
                route(arm, middle, end, choices);
            }
        }
    }
    let mut samples = Vec::new();
    for size in [16_usize, 64, 256, 1024] {
        let steps = vec![ProofStep::Dispatch {
            ensuring: None,
            labels: crate::surface::proof_certificate::DispatchLabels::Cases(
                (0..size).map(fact).collect(),
            ),
            arms: (0..size)
                .map(|_| ProofCertificate::from_steps(vec![ProofStep::Step]).unwrap())
                .collect(),
            finished: (0..size).collect(),
        }];
        let choices = (0..size)
            .chain([size - 1])
            .enumerate()
            .map(|(exit, arm)| {
                let mut values = Vec::new();
                route(arm, 0, size, &mut values);
                if arm == size - 1 {
                    values.push(exit == arm);
                }
                values
                    .into_iter()
                    .map(|value| SurfacePathChoice {
                        occurrence: 1,
                        selector: SurfacePathSelector::Proposition(fact(size)),
                        value,
                        tactic_offset: 0,
                        scope_end: None,
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let exits = choices
            .iter()
            .map(|choices| SurfaceAlternative {
                steps: vec![ProofStep::Finish],
                choices,
                terminal_choices: None,
                boolean_return: None,
            })
            .collect();
        let (groups, work) = crate::instrumentation::measure_deterministic_work(|| {
            group_exits_by_surface_leaf(&steps, exits).unwrap()
        });
        assert_eq!(groups.len(), size);
        assert!(groups[..size - 1].iter().all(|group| group.len() == 1));
        let [first, second] = groups[size - 1].as_slice() else {
            panic!("both exits of the last arm share its leaf");
        };
        assert!(first.choices[0].value && !second.choices[0].value);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 5 + 64,
            "placing exits grew faster than the split: {samples:?}"
        );
    }
}
