// Scaling tests of `src/kernel/tests/external_array_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn external_array_unknown_states_and_noop_maps_scale_with_representation() {
    let mut samples = Vec::new();
    for count in [8, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = external(930_000);
        let target = external(930_001);
        let before = SymbolicMemory::new();
        let (memory, work) = crate::instrumentation::measure_deterministic_work(|| {
            let memory = copy(before.clone(), &target, &source, count);
            let mut variables = std::collections::BTreeSet::new();
            crate::kernel::reasoning::collect_memory_bitvector_variables(&memory, &mut variables);
            assert!(variables.len() <= 8, "{variables:?}");
            assert!(variables.contains(&Variable(930_000)));
            assert!(variables.contains(&Variable(930_001)));
            let unchanged = crate::kernel::reasoning::substitute_bitvector_variable_in_memory(
                &memory,
                Variable(999_999),
                &crate::kernel::test_terms::int32_literal(17),
            );
            assert_eq!(unchanged, memory);
            memory
        });
        assert_eq!(memory.cells.concrete().len(), 0);
        assert_eq!(memory.cells.runs().count(), 1);
        for index in [0, 1, count - 1] {
            assert_eq!(
                typed_load(&memory, &target.offset_by_bytes(index * 4)),
                typed_load(&before, &source.offset_by_bytes(index * 4))
            );
        }
        let saved = typed_load(&memory, &target);
        let changed = memory.store(
            source.clone(),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                99u32.into(),
            )),
        );
        assert_eq!(typed_load(&changed, &target), saved);
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 128),
        "{samples:?}"
    );
}

#[test]
fn external_array_execution_requires_full_authority() {
    let source = external(933_000);
    let target = external(933_001);
    let mut samples = Vec::new();
    for count in [1, 2, 4, 1024, 1_000_000] {
        for copy in [false, true] {
            for (read, write, mutable) in [
                (count, count, true),
                (count - 1, count, true),
                (count, count - 1, true),
            ] {
                let state = ExecutionState::new().with_resource_context(
                    ResourceContext::new().unchecked_with_facts([
                        view_memory_fact(source.clone(), 0, read),
                        own_memory_fact(target.clone(), 0, write),
                    ]),
                );
                let target_value = Pointer::new(target.clone(), ProgramType::UInt32Pointer);
                let (theorem, work) = crate::instrumentation::measure_deterministic_work(|| {
                    prove_execution_statement_execution(
                        state,
                        program_write_scalar_array_region(
                            ProgramExpression::value(ProgramValue::Pointer(target_value)),
                            if copy {
                                crate::kernel::program_expression::pointer_value(source.clone())
                            } else {
                                crate::kernel::program_expression::uint32_literal(7)
                            },
                            ProgramType::UInt32,
                            count,
                            copy,
                        ),
                    )
                    .unwrap()
                });
                let valid = (!copy || read == count) && write == count && mutable;
                assert_eq!(
                    matches!(
                        theorem.proposition(),
                        Proposition::ProgramStatementVerifies {
                            outcome: StatementOutcome::Normal(_),
                            ..
                        }
                    ),
                    valid,
                    "count={count}, copy={copy}, read={read}, write={write}, mutable={mutable}",
                );
                if valid && copy {
                    samples.push(work);
                }
            }
        }
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 2 + 128),
        "bulk authority checks must stay compact: {samples:?}"
    );
}

#[test]
fn external_array_copy_statement_retains_the_uncached_source_point() {
    let mut samples = Vec::new();
    for count in [2, 8, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = external(933_002);
        let target = external(933_003);
        let state = ExecutionState::new()
            .begin_function_entry_memory()
            .with_resource_context(ResourceContext::new().unchecked_with_facts([
                view_memory_fact(source.clone(), 0, count),
                own_memory_fact(target.clone(), 0, count),
            ]));
        let point = state.program_point();
        assert!(state.memory().known_value(&source).is_none());
        let statement = program_write_scalar_array_region(
            crate::kernel::program_expression::pointer_value(target.clone()),
            crate::kernel::program_expression::pointer_value(source.clone()),
            ProgramType::UInt32,
            count,
            true,
        );
        let (theorem, work) = crate::instrumentation::measure_deterministic_work(|| {
            prove_execution_statement_execution(state, statement).unwrap()
        });
        let Proposition::ProgramStatementVerifies {
            outcome: StatementOutcome::Normal(copied),
            ..
        } = theorem.proposition()
        else {
            panic!("the authorized region copy must execute");
        };
        let mut runs = copied.memory().cells.runs_in_block(&target.base);
        let run = runs.next().expect("a compact run for the unknown lanes");
        assert!(runs.next().is_none());
        assert_eq!(run.reading_source().id(), point.id());
        assert_eq!(run.count(), count);
        let ExpressionOutcome::Value(ProgramValue::UInt32(word)) =
            copied.memory().load(&target.offset_by_bytes(4))
        else {
            panic!("expected a typed copied read");
        };
        let (version, address, kind) = word
            .operand_view()
            .written_read_parts()
            .expect("typed copied read");
        assert_eq!(kind, LoadKind::UInt32);
        assert_eq!(version.read_version_id(), point.id());
        assert_eq!(*address, source.offset_by_bytes(4));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|units| *units <= samples[0] * 2 + 128),
        "{samples:?}"
    );
}

#[test]
fn external_array_source_selection_skips_unrelated_parameter_cells() {
    let mut samples = Vec::new();
    for siblings in [1, 64, 2048] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = external(935_000);
        let target = Address::new("local:indexed-copy".into(), AddressOffset::constant(0));
        let mut memory = SymbolicMemory::new()
            .with_block(target.base.clone(), 16)
            .store(
                source.clone(),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    9u32.into(),
                )),
            );
        for index in 0..siblings {
            memory = memory.store(
                external(936_000 + index),
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    11u32.into(),
                )),
            );
        }
        // The copy reads its source where it runs, a point held before it.
        let site = ProgramPoint::starting_at(&memory);
        let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory
                .write_scalar_array_region_at(
                    &target,
                    ProgramType::UInt32,
                    4,
                    ProgramValue::pointer(source.clone()),
                    true,
                    false,
                    &PureFactContext::new(),
                    Some(&site),
                )
                .unwrap()
        });
        assert_eq!(
            typed_load(&copied, &target),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                9u32.into()
            ))
        );
        samples.push((siblings, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 256),
        "{samples:?}"
    );
}

#[test]
fn external_array_ambiguous_run_aliasing_forgets_without_length_work() {
    let mut samples = Vec::new();
    for count in [8, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = external(939_000);
        let target = external(939_001);
        let other = external(939_002);
        let memory = copy(SymbolicMemory::new(), &target, &source, count);
        let before = memory.clone();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.write_scalar_array_region(
                &other,
                ProgramType::UInt32,
                count,
                ProgramValue::pointer(target.clone()),
                true,
                false,
                &PureFactContext::new(),
            )
        });
        let copied = result.expect("ambiguous cache contents can be forgotten compactly");
        assert!(!copied.has_known_cell_at(&target));
        assert_eq!(copied.cells.runs().count(), 1);
        for index in [0, count - 1] {
            assert_eq!(
                typed_load(&copied, &other.offset_by_bytes(index * 4)),
                typed_load(&before, &target.offset_by_bytes(index * 4))
            );
        }
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 128),
        "{samples:?}"
    );
}
