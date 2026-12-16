// Scaling tests of the return join in src/surface/proof/driver/scripts.rs.
use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, root_condition};
use crate::kernel::{CompareRelation, MachineIntegerType};

#[test]
fn return_join_visits_fact_suffixes() {
    fn fact(id: u64) -> Proposition {
        Proposition::condition_is(
            root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&int32_var(Variable(id)), &int32_literal(0)],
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
            use crate::surface::proof::driver::branching::{ArmResult, interpret_arms};

            let checked = interpret_arms(
                [&left, &right],
                |end| {
                    let mut facts = ReturnJoinFacts::default();
                    facts.intersect(end.introduced_since(&root).unwrap(), |_| {
                        Some(spelling.clone())
                    });
                    Ok(ArmResult::continuing(facts, ()))
                },
                ReturnJoinFacts::join,
            )
            .unwrap();
            checked
                .continuation
                .unwrap()
                .into_common()
                .collect::<Vec<_>>()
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
