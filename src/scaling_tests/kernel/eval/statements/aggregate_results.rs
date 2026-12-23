#[test]
fn aggregate_step_results_cost_their_fields_instead_of_unrelated_state() {
    for unrelated in [false, true] {
        let mut work_by_size = Vec::new();
        for size in [1, 16, 256] {
            let _session = VerificationSession::enter();
            let fields = if unrelated { 1 } else { size };
            let (mut state, source, layout) = fixture(fields);
            if unrelated {
                for i in 0..size {
                    let pointer = SymbolicMemory::local_pointer(format!("other{i}"));
                    state.set_memory(
                        state
                            .memory()
                            .clone()
                            .with_block(pointer.base.clone(), 4)
                            .store(pointer, int32(i)),
                    );
                }
            }
            let mut budget = ExecutionBudget::for_new_execution();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let result = materialize(&state, &source, &layout, &mut budget);
                end_aggregate_step_lifetimes(&result, &[0]).unwrap();
            });
            work_by_size.push((size as usize, work));
        }
        if unrelated {
            assert!(
                work_by_size
                    .iter()
                    .all(|(_, work)| *work <= work_by_size[0].1 + 64),
                "{work_by_size:?}"
            );
        } else {
            let base = work_by_size[0].1;
            assert!(
                work_by_size
                    .iter()
                    .all(|(size, work)| *work <= base * size * 2),
                "{work_by_size:?}"
            );
        }
    }
}

#[test]
fn opaque_exception_creation_ignores_unrelated_memory_and_types() {
    let mut costs = Vec::new();
    for size in [1, 32, 1024] {
        let _session = VerificationSession::enter();
        let mut state = ExecutionState::new();
        for index in 0..size {
            TypeParameterName::intern(&format!("Unrelated{index}"));
            let pointer = SymbolicMemory::local_pointer(format!("other{index}"));
            state.set_memory(
                state
                    .memory()
                    .clone()
                    .with_block(pointer.base.clone(), 4)
                    .store(pointer, int32(index)),
            );
        }
        let payload = TypeParameterName::intern("struct ParseError");
        let statement = ProgramStatement::ThrowOpaque(payload);
        let environment = ExecutionEnvironment::new();
        let assumptions = PureFactContext::default();
        let mut budget = ExecutionBudget::for_new_execution();
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            execute_execution_statement_paths(
                &state,
                &statement,
                &assumptions,
                ExecutionContext::verify_loops(&environment),
                &mut budget,
            )
            .unwrap()
        });
        let StatementOutcome::Throw {
            value,
            state: thrown,
        } = &paths[0].outcome
        else {
            panic!("expected opaque throw");
        };
        assert_eq!(value.program_type(), ProgramType::Parameter(payload));
        assert_eq!(thrown.memory(), state.memory());
        let next = execute_execution_statement_paths(
            &state,
            &statement,
            &assumptions,
            ExecutionContext::verify_loops(&environment),
            &mut budget,
        )
        .unwrap();
        let StatementOutcome::Throw { value: other, .. } = &next[0].outcome else {
            panic!("expected second throw");
        };
        assert_ne!(value, other, "each construction introduces a fresh value");
        costs.push(work);
    }
    assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
}

use crate::kernel::borrows::BorrowLedger;

/// The copy forgets one padding run per gap in its own layout. Blocks it does
/// not touch add no work, and more fields add work in proportion.
#[test]
fn aggregate_copy_forgets_padding_without_visiting_unrelated_memory() {
    let measure = |fields: u32, unrelated: u32| {
        let _session = VerificationSession::enter();
        let (state, source, layout) = fixture(fields);
        let target = SymbolicMemory::local_pointer("destination");
        let mut memory = state
            .memory()
            .clone()
            .with_block(target.base.clone(), layout.size_bytes());
        for index in 0..unrelated {
            let other = SymbolicMemory::local_pointer(format!("unrelated{index}"));
            memory = memory
                .with_block(other.base.clone(), 4)
                .store(other, int32(index));
        }
        let mut state = state.with_memory(memory);
        state.resources = state
            .resources
            .clone()
            .unchecked_with_fact(ResourceFact::own_memory(MemoryRange::object(
                target.clone(),
                layout.size(),
            )));
        let target_expression = ProgramExpression::value(ProgramValue::typed_pointer(
            target,
            ProgramType::UInt8.ptr(),
        ));
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            execute_program_aggregate_copy_paths(
                &state,
                &state,
                &target_expression,
                &source,
                &layout,
                AggregateCopyDestination::Assignment,
                &PureFactContext::new(),
                &mut ExecutionBudget::for_new_execution(),
            )
            .unwrap()
        });
        assert_eq!(paths.len(), 1);
        assert!(matches!(paths[0].outcome, StatementOutcome::Normal(_)));
        work
    };
    let unrelated = [1, 32, 1024].map(|size| measure(2, size));
    assert!(
        unrelated.iter().all(|work| *work <= unrelated[0] + 64),
        "{unrelated:?}"
    );
    let fields = [2, 8, 32, 128].map(|size| (size as usize, measure(size, 1)));
    let base = fields[0].1;
    assert!(
        fields.iter().all(|(size, work)| *work <= base * size),
        "{fields:?}"
    );
}

/// An array owned in pieces is checked piece by piece, not element by element:
/// lending one element of a longer array adds two questions per doubling.
#[test]
fn an_object_in_pieces_is_checked_without_visiting_each_element() {
    let measure = |count: u32| {
        let lent = 4 * (count / 3);
        let held = [(0, lent), (lent, lent + 4), (lent + 4, 4 * count)];
        crate::instrumentation::measure_deterministic_work(|| {
            let missing = unheld_part((0, 4 * count, 4), &|offset, bytes| {
                let end = offset + bytes;
                let covered = held.iter().any(|(from, to)| *from <= offset && end <= *to);
                (!covered).then_some((offset, bytes))
            });
            assert_eq!(missing, None);
        })
        .1
    };
    let work = [8u32, 64, 512, 4096, 32768].map(|count| (count, measure(count)));
    for (count, work) in work {
        assert!(work <= 1 + 4 * count.ilog2() as usize, "{count}: {work}");
    }

    // Nothing held is refused at the first element.
    let refuse = |offset, bytes| Some((offset, bytes));
    assert_eq!(unheld_part((8, 40, 4), &refuse), Some((8, 4)));
}

#[test]
fn aggregate_copy_builds_one_borrow_obligation_without_visiting_aliases_or_borrows() {
    let _session = VerificationSession::enter();
    let (state, source, layout) = fixture(2);
    let target = SymbolicMemory::local_pointer("destination");
    let state = state.clone().with_memory(
        state
            .memory()
            .clone()
            .with_block(target.base.clone(), layout.size_bytes()),
    );
    let resources = state
        .resources()
        .clone()
        .unchecked_with_fact(ResourceFact::own_memory(MemoryRange::object(
            target.clone(),
            layout.size(),
        )));
    let state = state.with_resource_context(resources);
    let target_expression = ProgramExpression::value(ProgramValue::typed_pointer(
        target.clone(),
        ProgramType::UInt8.ptr(),
    ));
    for grow_aliases in [true, false] {
        let mut work = Vec::new();
        for size in [4_u64, 16, 64] {
            let mut ledger = BorrowLedger::new();
            let lender = ledger.fresh_participant().unwrap();
            let borrower = ledger.fresh_participant().unwrap();
            let mut assumptions = PureFactContext::new();
            if grow_aliases {
                for i in 0..size {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &target.clone(),
                            &Address::symbolic(Variable(9_831_000 + i)),
                        ),
                        true,
                    );
                }
            }
            let mut last = None;
            for i in 0..if grow_aliases { 1 } else { size } {
                let owner =
                    ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                        Address::symbolic(Variable(9_832_000 + i)),
                        0,
                        1,
                    ));
                let support = ResourceContext::new()
                    .unchecked_with_fact(owner.clone())
                    .unique_owned_occurrence_for_fact(&owner)
                    .unwrap()
                    .0;
                let opening = ledger.lend(lender, borrower, support, owner).unwrap();
                ledger = ledger.apply(&opening.transition).unwrap();
                last = Some(opening);
            }
            let copy = |ledger: &BorrowLedger| {
                let state = state.clone().with_borrow_ledger(Some(ledger.clone()));
                let mut paths = execute_program_aggregate_copy_paths(
                    &state,
                    &state,
                    &target_expression,
                    &source,
                    &layout,
                    AggregateCopyDestination::Assignment,
                    &assumptions,
                    &mut ExecutionBudget::for_new_execution(),
                )
                .unwrap();
                assert_eq!(paths.len(), 1);
                paths.pop().unwrap()
            };
            let (path, units) =
                crate::instrumentation::measure_deterministic_work(|| copy(&ledger));
            assert!(
                matches!(path.outcome, StatementOutcome::Normal(_)),
                "{:?}",
                path.outcome
            );
            let [obligation] = path.obligations.as_slice() else {
                panic!("expected one separation obligation");
            };
            let Proposition::ResourceSeparate { left, .. } = obligation.proposition() else {
                panic!("expected a separation obligation");
            };
            let expected = Resource::Memory(MemoryRange::from_pointer_value(
                &Pointer::new(target.clone(), ProgramType::UInt8.ptr()),
                &crate::kernel::test_terms::int32_literal(0),
                &crate::kernel::test_terms::int32_literal(layout.size_bytes()),
                1,
            ));
            assert_eq!(left.as_ref(), &expected);
            work.push(units);

            if grow_aliases {
                let opening = last.unwrap();
                let returned = ledger
                    .transfer(opening.root_share, borrower, lender)
                    .unwrap();
                let ledger = ledger.apply(&returned).unwrap();
                let ended = ledger.end(opening.scope, lender).unwrap();
                let ledger = ledger.apply(&ended).unwrap();
                let path = copy(&ledger);
                assert!(matches!(path.outcome, StatementOutcome::Normal(_)));
                assert!(path.obligations.is_empty());
            }
        }
        assert!(
            work.iter().all(|units| *units <= work[0] + 32),
            "{grow_aliases}: {work:?}"
        );
    }
}

#[test]
fn aggregate_copy_refuses_scalar_matches_without_assembling_the_arms() {
    use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport, KernelTermImport};

    let _session = VerificationSession::enter();
    let (state, pointer, layout) = fixture(2);
    let ty = KernelType::Program(ProgramType::Int32);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = KernelMatch::fixture(
        ty.clone(),
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: BindingNames::default(),
            },
            KernelTerm::variable(ty, Variable(996_024)),
        )],
    )
    .unwrap()
    .into_term();
    let scalar = ProgramExpression::value(ExecutionValue::Shared(matched));
    let machine_exports = KernelTermExport::machine_export_count();
    let arm_outputs = KernelMatch::scalar_output_count();
    for (target, source) in [(&pointer, &scalar), (&scalar, &pointer)] {
        let paths = execute_program_aggregate_copy_paths(
            &state,
            &state,
            target,
            source,
            &layout,
            AggregateCopyDestination::Assignment,
            &PureFactContext::new(),
            &mut ExecutionBudget::for_new_execution(),
        )
        .unwrap();
        // A dropped path would leave any other path standing for the copy.
        assert!(matches!(
            paths.as_slice(),
            [StatementExecutionPath {
                outcome: StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                ..
            }]
        ));
    }
    assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
    assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
}
