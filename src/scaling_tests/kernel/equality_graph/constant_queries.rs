use super::*;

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
                    StoredConditionTerm::int64_equal(
                        OldMachineTerm::Variable(Variable(998800 + i)),
                        OldMachineTerm::int64_constant(3),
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
