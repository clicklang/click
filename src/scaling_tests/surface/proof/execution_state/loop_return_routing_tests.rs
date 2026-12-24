// Scaling tests of `src/surface/proof/execution_state.rs` (module `loop_return_routing_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::int32_literal_value;

#[test]
fn loop_return_closer_routing_scales_with_certificate_size() {
    for size in [16, 64, 256] {
        let mut steps = Vec::new();
        let mut returns = Vec::new();
        for index in 0..size {
            steps.push(ProofStep::Loop(CertificateStructuralClause {
                source_occurrence: None,
                region: CodeRegion::Loop(index),
                label: None,
                decreases: None,
                diverges: false,
                representation_invariant: None,
                items: Vec::new(),
                resources: Vec::new(),
                initialize_proof: None,
                ensuring: None,
                otherwise_proof: None,
                preserve_proof: Some(Box::new(
                    ProofCertificate::from_steps(vec![ProofStep::Step]).unwrap(),
                )),
            }));
            returns.push((
                Arc::new(LoopReturnProof {
                    source_occurrence: None,
                    otherwise: None,
                    loop_index: index,
                    owners: PersistentSequence::default(),
                    arm_route: Vec::new(),
                    tactics: PersistentSequence::default(),
                    capture: None,
                    batch_captures: imbl::OrdMap::new(),
                }),
                Vec::new(),
                vec![ProofTactic::CloseByFact],
                Vec::new(),
            ));
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            append_loop_return_closers(&mut steps, &returns, None)
        });
        result.unwrap();
        assert!(work <= 8 * size, "{size} loops required {work} work units");
        for step in steps {
            let ProofStep::Loop(clause) = step else {
                unreachable!()
            };
            assert!(matches!(
                clause.preserve_proof.unwrap().steps(),
                [ProofStep::Step, ProofStep::CloseByFact]
            ));
        }
    }
}

#[test]
fn surface_suffix_append_borrows_steps_on_a_small_stack() {
    for depth in [4usize, 16, 64, 112, 256] {
        for selected in [false, true] {
            std::thread::Builder::new()
                .name(format!("surface-suffix-{depth}-{selected}"))
                .stack_size(2 * 1024 * 1024)
                .spawn(move || {
                    // All fixture steps are already simple. Build their
                    // shared lists directly so this test isolates appending.
                    let certificate = ProofCertificate::from_validated_steps;
                    let mut existing = certificate(vec![ProofStep::Step]);
                    let mut suffix = certificate(vec![ProofStep::CloseByFact]);
                    for index in 0..depth {
                        let condition = SyntaxProposition::Comparison {
                            left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                format!("b{index}").into(),
                            )),
                            operator: ComparisonOperator::Equal,
                            right: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                int32_literal_value(1),
                            )),
                        };
                        existing = certificate(vec![ProofStep::If {
                            condition: condition.clone(),
                            ensuring: None,
                            then_proof: Box::new(existing),
                            else_proof: Box::new(certificate(vec![ProofStep::Step])),
                        }]);
                        if selected {
                            suffix = certificate(vec![ProofStep::If {
                                condition,
                                ensuring: None,
                                then_proof: Box::new(suffix),
                                else_proof: Box::new(certificate(vec![ProofStep::CloseByFact])),
                            }]);
                        }
                    }
                    let mut steps = existing.into_steps();
                    let step = suffix.into_steps().pop().unwrap();
                    SURFACE_LEAF_VISITS.with(|visits| visits.set(0));
                    append_surface_step_to_leaves(&mut steps, step);
                    let visits = SURFACE_LEAF_VISITS.with(|visits| visits.get());
                    assert_eq!(visits, 2 * depth + 1);
                    let mut pending = vec![steps.as_slice()];
                    let mut leaves = 0;
                    while let Some(steps) = pending.pop() {
                        match steps {
                            [
                                ProofStep::If {
                                    then_proof,
                                    else_proof,
                                    ..
                                },
                            ] => {
                                pending.push(then_proof.steps());
                                pending.push(else_proof.steps());
                            }
                            [ProofStep::Step, ProofStep::CloseByFact] => leaves += 1,
                            _ => panic!("unexpected appended leaf"),
                        }
                    }
                    assert_eq!(leaves, depth + 1);
                })
                .unwrap()
                .join()
                .unwrap();
        }
    }
}
