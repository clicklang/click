// Scaling tests of `src/kernel/search/proposition_search.rs` (module `disjunction_work_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

// A generated unsigned-arithmetic guard is `false or bound`. Checking its
// available bound must not search unrelated facts for a proof of false.
#[test]
fn false_disjunct_does_not_scan_unrelated_context_before_available_bound() {
    let bound = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(950_000))),
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(20)),
            ],
        ),
        true,
    );
    let goal = Proposition::Or(
        Box::new(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        )),
        Box::new(bound.clone()),
    );
    let mut samples = Vec::new();
    for size in [32, 128, 512] {
        let mut context = PureFactContext::new().assume_proposition(bound.clone());
        for index in 0..size {
            context = context.assume_condition_field(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual,
                    [
                        crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(
                            960_000 + index,
                        ))),
                        crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(100)),
                    ],
                ),
                true,
            );
        }
        let (proof, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_proposition(&(context), &goal)
                .expect("the bound is stated")
        });
        assert!(proof.check(&context));
        assert!(!proof.check(&PureFactContext::new()));
        samples.push((size, work));
    }
    assert!(samples[2].1 <= samples[0].1 + 64, "{samples:?}");
}
