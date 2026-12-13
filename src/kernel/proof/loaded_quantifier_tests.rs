use super::*;
use crate::kernel::proof::PureFactStore;
use crate::kernel::{Address, AddressOffset, LoadKind, SymbolicMemory, intern_memory};

fn loaded_fact(memory: &SharedMemory, binder: Variable, shared: bool) -> Proposition {
    loaded_fact_of_format(memory, binder, shared, MachineIntegerType::Int32)
}

fn loaded_fact_of_format(
    memory: &SharedMemory,
    binder: Variable,
    shared: bool,
    format: MachineIntegerType,
) -> Proposition {
    crate::kernel::reasoning::prepare_memory_variable_index(memory.as_ref());
    let left = OldMachineTerm::var(binder);
    let right = OldMachineTerm::written_binary(
        format,
        MachineBinaryOp::Subtract,
        OldMachineTerm::var(Variable(910_001)),
        OldMachineTerm::var(Variable(910_002)),
    );
    let guard = if shared {
        crate::kernel::IntegerComparisonOperator::LessThan.written(
            IntegerTerm::from_machine(format, crate::kernel::MachineOperandView::Old(&left))
                .unwrap()
                .into(),
            IntegerTerm::from_machine(format, crate::kernel::MachineOperandView::Old(&right))
                .unwrap()
                .into(),
        )
    } else {
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            format,
            CompareRelation::LessThan,
            [
                crate::kernel::MachineOperandView::Old(&left),
                crate::kernel::MachineOperandView::Old(&right),
            ],
        )
    };
    let read = OldMachineTerm::read_named(
        ProgramPoint::at(memory),
        Box::new(Address::new(
            "loaded-quantifier".into(),
            match format {
                MachineIntegerType::Int32 => {
                    AddressOffset::scaled_int32_node(OldMachineTerm::var(binder), 4)
                }
                MachineIntegerType::Int64 | MachineIntegerType::UInt64 => {
                    AddressOffset::scaled_int64_node(
                        OldMachineTerm::var(binder),
                        4,
                        format == MachineIntegerType::UInt64,
                    )
                }
                MachineIntegerType::UInt32 => AddressOffset::constant(0),
                _ => unreachable!(),
            },
        )),
        LoadKind::Int32,
    );
    crate::kernel::quantifiers::test_forall(
        Default::default(),
        binder,
        Sort::machine_integer(format),
        Proposition::Implies(
            Box::new(Proposition::condition_is(guard, true)),
            Box::new(Proposition::condition_is(
                StoredConditionTerm::int32_equal(read, OldMachineTerm::constant(0)),
                true,
            )),
        ),
    )
}

#[test]
fn loaded_quantifier_matches_shared_guard_but_keeps_exact_read_and_binder() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new().with_block("loaded-quantifier", 64));
    let native = loaded_fact(&memory, Variable(920_001), false);
    let shared = loaded_fact(&memory, Variable(920_002), true);
    for (source, requested) in [(&native, &shared), (&shared, &native)] {
        let facts = PureFactStore::from_ordered(std::slice::from_ref(source));
        assert_eq!(
            facts.matching_quantified_fact(requested),
            Some(source.clone())
        );
        assert!(quantified_binder_equivalent(source, requested));
    }
    let changed_memory = intern_memory(memory.as_ref().clone().store(
        Address::new("loaded-quantifier".into(), AddressOffset::constant(0)),
        crate::kernel::test_terms::int32_literal_value(7),
    ));
    assert!(!quantified_binder_equivalent(
        &native,
        &loaded_fact(&changed_memory, Variable(920_002), true)
    ));
    for change in 0..6 {
        let mut different = shared.clone();
        let Proposition::ForAll { sort, body, .. } = &mut different else {
            unreachable!()
        };
        if change == 0 {
            *sort = Sort::ProgramInt64;
        }
        let Proposition::Implies(guard, conclusion) = body.as_mut() else {
            unreachable!()
        };
        let Proposition::ConditionIs(_, truth) = guard.as_mut() else {
            unreachable!()
        };
        if change == 1 {
            *truth = false;
        }
        let (format, relation, [left, right], truth) =
            conclusion.written_machine_comparison().unwrap();
        let right = if change == 2 {
            OldMachineTerm::constant(1)
        } else {
            right.clone()
        };
        let OldMachineTerm::MemoryLoad(point, pointer, kind) = left else {
            unreachable!()
        };
        let (mut pointer, mut kind) = (pointer.address().clone(), *kind);
        match change {
            3 => pointer.set_base("other-block".into()),
            4 => kind = LoadKind::UInt32,
            5 => pointer.set_offset(AddressOffset::scaled_int32_node(
                OldMachineTerm::var(Variable(920_003)),
                4,
            )),
            _ => {}
        }
        // A changed read is a new term, built by its constructor.
        let changed_left = OldMachineTerm::read_named(point.point().clone(), pointer, kind);
        **conclusion = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                relation,
                [
                    crate::kernel::MachineOperandView::Old(&changed_left),
                    crate::kernel::MachineOperandView::Old(&right),
                ],
            ),
            truth,
        );
        assert!(
            !quantified_binder_equivalent(&native, &different),
            "change {change}"
        );
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&native));
        assert!(
            facts.matching_quantified_fact(&different).is_none(),
            "change {change}"
        );
    }
}

#[test]
fn loaded_quantifier_guard_matching_preserves_machine_binder_width() {
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new().with_block("loaded-quantifier", 64));
        let native = loaded_fact_of_format(&memory, Variable(940_001), false, format);
        let shared = loaded_fact_of_format(&memory, Variable(940_002), true, format);
        for (source, requested) in [(&native, &shared), (&shared, &native)] {
            let facts = PureFactStore::from_ordered(std::slice::from_ref(source));
            assert_eq!(
                facts.matching_quantified_fact(requested),
                Some(source.clone()),
                "{format:?}"
            );
            let mut wrong_sort = requested.clone();
            let Proposition::ForAll { sort, .. } = &mut wrong_sort else {
                unreachable!()
            };
            *sort = Sort::machine_integer(if format == MachineIntegerType::UInt64 {
                MachineIntegerType::Int32
            } else {
                MachineIntegerType::UInt64
            });
            assert!(facts.matching_quantified_fact(&wrong_sort).is_none());
        }
    }
}

/// A read's state is keyed by its point, with no lookup in the state's
/// variable index (`design/point-named-reads.md`, 4g): the fast path
/// decides these facts without a prepared index, as the retained order does.
#[test]
fn loaded_quantifier_without_prepared_state_matches_retained_order() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new().with_block("loaded-quantifier", 64));
    let native = loaded_fact(&memory, Variable(950_001), false);
    let shared = loaded_fact(&memory, Variable(950_002), true);
    let same_binder = loaded_fact(&memory, Variable(950_001), true);
    for (source, requested) in [
        (&native, &shared),
        (&shared, &native),
        (&native, &same_binder),
        (&same_binder, &native),
    ] {
        crate::kernel::reasoning::clear_shared_memory_variables();
        assert_eq!(
            crate::kernel::proof::fact_keys::selected_state_quantified_alpha_equivalent(
                source, requested
            ),
            Some(true),
        );
        assert!(quantified_binder_equivalent(source, requested));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/proof/fact_reasoning/loaded_quantifier_tests.rs");
}
