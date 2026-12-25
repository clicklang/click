#[test]
fn string_literal_reference_work_ignores_other_literals_and_selected_byte_length() {
    for grow_bytes in [false, true] {
        let mut work_by_size = Vec::new();
        for size in [1, 16, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let count = if grow_bytes { 1 } else { size };
            let bytes = if grow_bytes { size } else { 1 };
            let literals = (0..count)
                .map(|i| {
                    let mut content = vec![b'x'; bytes];
                    content.push(0);
                    StringLiteral::new(StringLiteralId::new("literal_work", i as u32), content)
                })
                .collect();
            let function = program_function(
                ProgramType::Void,
                "literal_work",
                vec![],
                ProgramStatement::Skip,
            )
            .with_string_literals(literals);
            let state = initialize_program_function_globals(&ExecutionState::new(), &function);
            let expression =
                ProgramExpression::StringLiteral(StringLiteralId::new("literal_work", 0));
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::eval::evaluate_expression_value_paths(
                    &state,
                    &expression,
                    &PureFactContext::default(),
                    &mut ExecutionBudget::for_new_execution(),
                )
                .unwrap()
            });
            work_by_size.push(work);
        }
        assert!(
            work_by_size
                .iter()
                .all(|work| *work <= work_by_size[0] + 64),
            "{work_by_size:?}"
        );
    }
}

#[test]
fn statement_completion_ignores_unrelated_blocks_and_string_literals() {
    for with_literals in [false, true] {
        let samples = [4, 16, 64].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let mut memory = SymbolicMemory::new();
            for i in 0..size {
                let block = if with_literals {
                    let identity = StringLiteralId::new("statement_completion", i);
                    SymbolicMemory::string_literal_pointer(&identity, b"ok\0").base.clone()
                } else {
                    AddressBase::Heap(u64::from(i))
                };
                memory = if with_literals {
                    memory.with_read_only_block(block, 3)
                } else {
                    memory.with_block(block, 3)
                };
            }
            let state = ExecutionState::new().with_memory(memory);
            let (execution, work) = crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::prove_symbolic_execution_statement_verification_paths_with_environment(
                    state,
                    ProgramStatement::Skip,
                    PureFactContext::new(),
                    ExecutionEnvironment::new(),
                    ExecutionSemantics::APPLY_CALL_RULES_AND_VERIFY_LOOPS,
                )
            });
            let [path] = execution.paths() else {
                panic!("expected a checked statement");
            };
            assert!(path.obligations().is_empty());
            assert!(path.facts().is_empty());
            work
        });
        eprintln!("statement work with 4/16/64 blocks, literals={with_literals}: {samples:?}");
        assert_eq!(samples, [samples[0]; 3]);
    }
}

/// A caller holds a view of each literal of the functions it calls. Installing
/// them is linear in their number, and later work ignores the ones it does not
/// name.
#[test]
fn callee_literal_views_are_installed_linearly_and_then_ignored() {
    let samples = [8u32, 32, 128].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let literal = |i| StringLiteral::new(StringLiteralId::new("callee", i), b"ok\0".to_vec());
        let callee = program_function(ProgramType::Void, "callee", vec![], ProgramStatement::Skip)
            .with_string_literals((0..size).map(literal).collect());
        let caller = program_function(ProgramType::Void, "caller", vec![], ProgramStatement::Skip)
            .with_callee_static_storage(vec![callee]);
        let (state, install) = crate::instrumentation::measure_deterministic_work(|| {
            initialize_program_function_globals_owned(ExecutionState::new(), &caller, false)
        });
        assert_eq!(state.resources().facts().len(), size as usize);
        let first = SymbolicMemory::string_literal_pointer(literal(0).identity(), b"ok\0");
        let facts = PureFactContext::new();
        let (readable, read) = crate::instrumentation::measure_deterministic_work(|| {
            state.resources().permits_memory_read(&first, 1, &facts)
        });
        assert!(readable);
        assert!(!state.resources().facts().iter().any(ResourceFact::is_own));
        let (_, step) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::prove_symbolic_execution_statement_verification_paths_with_environment(
                state,
                ProgramStatement::Skip,
                PureFactContext::new(),
                ExecutionEnvironment::new(),
                ExecutionSemantics::APPLY_CALL_RULES_AND_VERIFY_LOOPS,
            )
        });
        (install, read, step)
    });
    eprintln!("callee literals 8/32/128 (install, read, step): {samples:?}");
    let [
        (small, read, step),
        (_, middle_read, middle_step),
        (large, large_read, large_step),
    ] = samples;
    assert!(large <= small * 20, "{samples:?}");
    assert_eq!([middle_step, large_step], [step; 2]);
    assert!(middle_read <= read + 16 && large_read <= read + 16);
}

/// Finding that a returned pointer names a viewed literal, and that an owned
/// cell lies apart from it, ignores the other literals the caller views.
#[test]
fn a_pointer_equal_to_a_literal_finds_its_view_past_other_literals() {
    let samples = [8u32, 32, 128].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let literal = |i| StringLiteral::new(StringLiteralId::new("callee", i), b"ok\0".to_vec());
        let callee = program_function(ProgramType::Void, "callee", vec![], ProgramStatement::Skip)
            .with_string_literals((0..size).map(literal).collect());
        let caller = program_function(ProgramType::Void, "caller", vec![], ProgramStatement::Skip)
            .with_callee_static_storage(vec![callee]);
        let state =
            initialize_program_function_globals_owned(ExecutionState::new(), &caller, false);
        let first = SymbolicMemory::string_literal_pointer(literal(0).identity(), b"ok\0");
        let returned = Address::symbolic(Variable(93_000));
        let owned = Address::symbolic(Variable(93_001));
        let facts =
            crate::kernel::proof::PureFactStore::from_ordered(&[Proposition::condition_is(
                StoredConditionTerm::address_equal(&returned, &first),
                true,
            )]);
        let facts = facts.assumptions();
        let bytes = |base: &Address| {
            use crate::kernel::test_terms as t;
            t::int32_width_range(base.clone(), t::int32_literal(0), t::int32_literal(3), 1)
        };
        let resources = ResourceContext::new_with_equalities(facts)
            .unchecked_with_facts(state.resources().facts().iter().cloned())
            .unchecked_with_fact(ResourceFact::own(Resource::Memory(bytes(&owned))));
        let view = ResourceFact::view_memory(bytes(&returned));
        let (views, find) = crate::instrumentation::measure_deterministic_work(|| {
            resources.view_occurrences_for_fact(&view, facts)
        });
        let [found] = views[..] else {
            panic!(
                "one view covers the returned pointer: {views:?}, equal: {}",
                facts.pointers_known_equal(&returned, &first)
            );
        };
        let found = resources.view_fact_for_occurrence(found).unwrap();
        assert_eq!(found.memory_range().unwrap().base(), &first);
        let apart = |left: &Address, right: &Address| {
            facts.proves_held_resources_separate(
                &resources,
                &Resource::Memory(bytes(left)),
                &Resource::Memory(bytes(right)),
            )
        };
        let (separate, separation) =
            crate::instrumentation::measure_deterministic_work(|| apart(&owned, &returned));
        assert!(separate && apart(&first, &owned));
        assert!(!apart(&returned, &first));
        (find, separation)
    });
    eprintln!("returned literal among 8/32/128 (find, separate): {samples:?}");
    let [(find, separate), rest @ ..] = samples;
    for (larger_find, larger_separate) in rest {
        assert!(larger_find <= find + 16, "{samples:?}");
        assert!(larger_separate <= separate + 32, "{samples:?}");
    }
}
