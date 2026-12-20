use super::*;
use crate::kernel::test_terms as terms;
#[test]
fn shared_wide_constant_capture_scales_with_dag_and_selected_sources() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 96] {
        for unrelated in [0, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let ty = MachineIntegerType::UInt64;
            let variable =
                |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
            let mut root = variable(998771);
            let source = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal.condition(
                    IntegerTerm::Machine(
                        SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap(),
                    ),
                    IntegerTerm::constant(1.into()),
                ),
                true,
            );
            let mut parent = PureFactContext::new();
            for i in 0..unrelated {
                parent = parent.assume_condition_field(
                    terms::root_condition::int64_equal(
                        terms::machine_variable(MachineIntegerType::Int64, Variable(998800 + i)),
                        terms::int64_literal(3),
                    ),
                    true,
                );
            }
            let child = parent.clone().assume_proposition(source.clone());
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
            }
            let operand = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                let read = |context: &PureFactContext| {
                    capture_implicit_consulted_premises(|| {
                        context.wide_constant_from_equalities_view(operand.operand_view())
                    })
                };
                assert_eq!(read(&parent), None);
                let (value, sources) = collect_consulted_premises(|| read(&child));
                assert_eq!(value, Some(2u64.wrapping_pow(size)));
                assert!(sources.contains(&source));
                assert_eq!(read(&parent), None);
            });
            assert!(!operand.has_boxed_operand());
            samples.push((size as usize, unrelated, work));
        }
    }
    for pair in samples.as_chunks::<2>().0 {
        assert!(pair[1].2 <= pair[0].2 + 32, "{samples:?}");
    }
    for pair in samples.as_chunks::<2>().0.windows(2) {
        let (small, _, sw) = pair[0][0];
        let (large, _, lw) = pair[1][0];
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn wide_citation_lookup_visits_only_the_selected_numeric_bucket() {
    let mut samples = Vec::new();
    for unrelated in [0, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int64;
        let endpoint =
            |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
        let selected = endpoint(982_913);
        let equality = |root: &KernelTerm, bits| {
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                ty,
                CompareRelation::Equal,
                [root.clone(), KernelTerm::machine_word(ty, bits)],
            ))
            .unwrap()
        };
        let premise = equality(&selected, 17);
        let mut facts = PureFactContext::new().assume_condition_field(premise.clone(), true);
        for i in 0..unrelated {
            facts =
                facts.assume_condition_field(equality(&endpoint(983_000 + i), u128::from(i)), true);
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut entries = facts
                .equality_graph
                .wide_constant_neighbors(V::Shared(&selected));
            let (neighbor, source) = entries.next().expect("selected wide equality");
            assert_eq!(neighbor.int64_constant(), Some(17));
            assert!(
                matches!(source, Proposition::ConditionIs(condition, true) if condition.root() == premise.root())
            );
            assert!(entries.next().is_none());
        });
        samples.push(work);
    }
    assert!(
        samples[1..].iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

/// A decision whose wide-constant query cuts a cycle is answered by the
/// decision memo when it repeats in the same context: the cut belongs to
/// that query, so the decision's refusal is recorded. Each repeat costs a
/// memo lookup, a fraction of the first decision.
#[test]
fn repeated_decisions_over_a_cycle_cut_constant_reuse_the_recorded_refusal() {
    use crate::kernel::{CompareRelation, MachineOperandView, Proposition, StoredConditionTerm};
    for repeats in [4_usize, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        EqualityGraph::clear_constant_query_memos();
        let ty = MachineIntegerType::UInt64;
        let p = terms::uint64_var(Variable(998_901));
        let m = terms::uint64_var(Variable(998_902));
        let one = terms::uint64_literal(1);
        let equal = |left: &KernelTerm, right: &KernelTerm| {
            StoredConditionTerm::written_machine_comparison(
                ty,
                CompareRelation::Equal,
                [left, right].map(MachineOperandView::Shared),
            )
        };
        // p and m define each other and neither has a literal.
        let context = [
            equal(
                &p,
                &terms::machine_binary(ty, MachineBinaryOp::Add, m.clone(), one.clone()),
            ),
            equal(
                &m,
                &terms::machine_binary(ty, MachineBinaryOp::Subtract, p.clone(), one),
            ),
        ]
        .into_iter()
        .map(|condition| Proposition::condition_is(condition, true))
        .fold(PureFactContext::new(), PureFactContext::assume_proposition);
        let query = terms::machine_binary(
            ty,
            MachineBinaryOp::Add,
            p,
            terms::machine_binary(ty, MachineBinaryOp::Multiply, m, terms::uint64_literal(2)),
        );
        let condition = equal(&query, &terms::uint64_literal(7));
        let (first, first_work) =
            crate::instrumentation::measure_deterministic_work(|| context.decide(&condition));
        assert_eq!(first, None);
        let ((), repeat_work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 1..repeats {
                assert_eq!(context.decide(&condition), None);
            }
        });
        // Each repeat is a memo lookup, not the decision again: before the
        // cut stayed local, every repeat cost about as much as the first.
        assert!(
            repeat_work * 4 <= (repeats - 1) * first_work,
            "{repeats} repeats: {repeat_work} work after a first decision of {first_work}"
        );
    }
}
