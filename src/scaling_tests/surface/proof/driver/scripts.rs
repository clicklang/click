// Scaling tests of the return join in src/surface/proof/driver/scripts.rs.
use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType, OldMachineTerm, StoredConditionTerm};

#[test]
fn return_join_visits_fact_suffixes() {
    fn fact(id: u64) -> Proposition {
        Proposition::condition_is(
            StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(id))),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(0)),
                ],
            ),
            true,
        )
    }
    let _session = crate::kernel::VerificationSession::enter();
    let shared = fact(10_000);
    let spelling = SyntaxProposition::Comparison {
        left: SyntaxTerm::IntegerLiteral("0".into()),
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::IntegerLiteral("0".into()),
    };
    let measure = |inherited: u64, added: u64| {
        let root = (0..inherited).fold(PureFactStore::default(), |store, id| {
            store.with_kernel_checked_fact(fact(id))
        });
        let arm = |start| {
            (start..start + added).fold(
                root.with_kernel_checked_fact(shared.clone()),
                |store, id| store.with_kernel_checked_fact(fact(id)),
            )
        };
        let [left, right] = [arm(20_000), arm(30_000)];
        let (common, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut join = ReturnJoinFacts::default();
            for end in [&left, &right] {
                join.intersect(end.introduced_since(&root).unwrap(), |_| {
                    Some(spelling.clone())
                });
            }
            join.into_common().collect::<Vec<_>>()
        });
        assert_eq!(common, [(shared.clone(), spelling.clone())]);
        work
    };

    let inherited_work = [16, 64, 256].map(|inherited| measure(inherited, 4));
    assert_eq!(inherited_work, [inherited_work[0]; 3]);
    let arm_work = [4, 8, 16].map(|added| measure(16, added));
    assert!(
        arm_work
            .windows(2)
            .all(|pair| pair[1] > pair[0] && pair[1] <= 3 * pair[0])
    );
}
