// Scaling tests of `src/kernel/loops.rs` (module `loop_exit_shared_fact_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn common_loop_exit_facts_have_input_sized_work() {
    let mut work = Vec::new();
    for count in [4usize, 8, 16, 32] {
        // Every size starts with the same empty decision cache. The larger
        // fixtures reuse the smaller ones' loop variables and literal values.
        let _session = crate::kernel::VerificationSession::enter();
        let fresh = ProgramValue::Int32(OldMachineTerm::Variable(Variable(100)));
        let (facts, measured) = crate::instrumentation::measure_deterministic_work(|| {
            let exits = (0..count)
                .map(|value| {
                    let mut restatement = LoopExitRestatement::default();
                    restatement.pin(
                        &fresh,
                        &ProgramValue::Int32(OldMachineTerm::constant(value as u32)),
                    );
                    restatement.restate(
                        vec![
                            ExecutionPureFact::new(fact(1, value as i64)),
                            ExecutionPureFact::new(fact(2, 7)),
                        ]
                        .into(),
                        Vec::new(),
                        crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
                        true,
                    )
                })
                .collect();
            join_loop_exit_paths(exits, LoopExitFactsMode::Common)
                .unwrap()
                .0
        });
        assert_eq!(facts.len(), 1);
        assert_eq!(facts.iter().next().unwrap().proposition(), &fact(2, 7));
        work.push(measured);
    }
    assert!(work.windows(2).all(|pair| pair[1] > pair[0]), "{work:?}");
    assert!(
        work.windows(2).all(|pair| pair[1] <= 3 * pair[0] + 32),
        "{work:?}"
    );
}
