#[test]
fn loadable_count_production_retains_growing_bound_dags() {
    let mut baselines = [None, None];
    for size in [4, 16, 64, 256] {
        let _session = VerificationSession::enter();
        for wide in [false, true] {
            let format = if wide {
                MachineIntegerType::UInt64
            } else {
                MachineIntegerType::Int32
            };
            let mut end = crate::kernel::test_terms::machine_variable(format, Variable(10993702));
            for _ in 0..size {
                end = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [end.clone(), end],
                );
            }
            let base = Address::symbolic(Variable(10993703));
            let range = if wide {
                crate::kernel::test_terms::uint64_range(
                    base,
                    crate::kernel::test_terms::uint64_literal(0),
                    end.clone(),
                    1,
                )
            } else {
                crate::kernel::test_terms::int32_width_range(base, 0, &end, 1)
            };
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..32 {
                    let Proposition::MemoryLoadable { bytes, .. } =
                        range.loadable_fact(&SymbolicMemory::new(), Default::default())
                    else {
                        unreachable!()
                    };
                    assert_eq!(bytes.root(), Some(&end));
                }
            });
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
            assert!(!end.has_cached_native_argument());
            assert_eq!(
                work,
                *baselines[usize::from(wide)].get_or_insert(work),
                "size={size}, wide={wide}"
            );
        }
    }
}

#[test]
fn virtual_interface_lookup_uses_one_method_key() {
    for size in [8, 32, 128, 512] {
        let mut environment = ExecutionEnvironment::new();
        for index in 0..size {
            let method = ProgramFunction::new(
                ProgramType::Void,
                format!("method_{index}"),
                vec![],
                ProgramStatement::Skip,
            )
            .with_contract(
                vec![],
                vec![],
                vec![],
                vec![FunctionContractClaim::body_safety()],
                true,
            );
            let rule = crate::kernel::program_external_function_rule(method).unwrap();
            environment = environment.with_cpp_virtual_rule(rule);
        }
        let name = format!("method_{}", size / 2);
        let ((hit, miss), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                environment.get_call_function(&name, CallDispatch::CppVirtual),
                environment.get_call_function("missing", CallDispatch::CppVirtual),
            )
        });
        assert_eq!(hit.unwrap().name(), name);
        assert!(miss.is_none());
        assert!(
            environment
                .get_call_function(&name, CallDispatch::Direct)
                .is_none()
        );
        assert_eq!(work, 2, "{size}: virtual interface lookup work");
    }
}

#[test]
fn reference_binding_rule_lookup_uses_one_conversion_key() {
    for size in [8, 32, 128, 512] {
        let mut environment = ExecutionEnvironment::new();
        let binding = |index| {
            ReferenceBindingContract::Rust(RustBindingContract {
                conversion: RustObjectConversion {
                    record: format!("Record{index}"),
                    trait_name: "Interface".into(),
                },
                kind: ReferenceBindingKind::AcquireShared,
            })
        };
        let descriptor = ProgramFunction::new(
            ProgramType::Void,
            "reference binding",
            vec![],
            ProgramStatement::Skip,
        )
        .with_contract(
            vec![],
            vec![],
            vec![],
            vec![FunctionContractClaim::body_safety()],
            true,
        );
        let rule = crate::kernel::program_external_function_rule(descriptor).unwrap();
        for index in 0..size {
            environment = environment.with_reference_binding_rule(binding(index), rule.clone());
            let cpp = ReferenceBindingContract::Cpp(CppBindingContract {
                conversion: CppObjectConversion::new(&format!("Record{index}"), "Interface"),
                kind: ReferenceBindingKind::AcquireShared,
            });
            environment = environment.with_reference_binding_rule(cpp, rule.clone());
        }
        let acquire = binding(size / 2);
        let release = acquire.release();
        let ((hit, miss), work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                environment.get_reference_binding_rule(&acquire),
                environment.get_reference_binding_rule(&release),
            )
        });
        assert!(hit.is_some());
        assert!(miss.is_none());
        assert_eq!(work, 2, "{size}: binding contract lookup work");
    }
}

#[test]
fn a_seeded_entry_and_its_unfold_quote_the_same_loadability_state() {
    let work = [1, 4, 16, 64].map(|size| {
        let _session = VerificationSession::enter();
        let start = crate::kernel::ExecutionState::new()
            .begin_function_entry_setup()
            .record_function_entry_memory();
        let address = |i: i64| {
            Address::new(
                crate::kernel::AddressBase::ExternalArgument,
                crate::kernel::AddressOffset::constant(4 * i),
            )
        };
        // Setup also introduces storage absent from the globals-only
        // memory that resolves the entry's own reads.
        let mut memory = start.memory().clone().with_block("input", 4);
        for i in 0..size {
            memory = memory.materialize_named_cell(
                address(i),
                crate::kernel::test_terms::int32_literal_value(i as u32),
            );
        }
        let entry = start
            .clone()
            .with_function_entry_memory(memory)
            .end_function_entry_setup();
        let mut after = entry.clone();
        for i in size..2 * size {
            let extra = after.memory().clone().materialize_named_cell(
                address(i),
                crate::kernel::test_terms::int32_literal_value(91),
            );
            after = after.with_materialized_memory_at_current_point(extra);
        }
        let quote = |state: &crate::kernel::ExecutionState| {
            Proposition::memory_loadable(
                state.memory(),
                state.memory_point(),
                address(0),
                crate::kernel::StoredMachineTerm::from(4),
                false,
            )
        };
        let (claimed, units) = crate::instrumentation::measure_deterministic_work(|| quote(&after));
        assert_eq!(claimed, quote(&entry));
        let Proposition::MemoryLoadable { memory, .. } = claimed else {
            unreachable!()
        };
        // The setup's storage, without the cells it named.
        assert_eq!(memory, start.memory().clone().with_block("input", 4));
        assert_ne!(&memory, start.memory());
        // Sharing a point identifier does not make an arbitrary memory
        // one of its views.
        let other = entry.memory().clone().with_block("other", 4);
        assert_eq!(entry.memory_point().state_memory(&other), other);
        units
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
fn a_loadability_fact_quotes_its_point_state_under_stacked_views() {
    // Each proof-only view names one more cell of the same entry state. A
    // fact at that point quotes the point's own memory, at the same cost
    // however many views are stacked on it.
    let mut work = Vec::new();
    for size in [1u64, 4, 16] {
        let _session = VerificationSession::enter();
        let entry = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let mut top = entry.clone();
        for index in 0..size {
            let named = top.memory().clone().materialize_named_cell(
                Address::new(
                    crate::kernel::AddressBase::ExternalArgument,
                    crate::kernel::AddressOffset::constant(4 * index as i64),
                ),
                crate::kernel::test_terms::int32_literal_value(index as u32),
            );
            top = top.with_materialized_memory_at_current_point(named);
        }
        assert_ne!(top.memory(), entry.memory());
        assert_eq!(top.memory_point().id(), entry.memory_point().id());
        let base = Address::new(
            crate::kernel::AddressBase::ExternalArgument,
            crate::kernel::AddressOffset::constant(0),
        );
        let (fact, units) = crate::instrumentation::measure_deterministic_work(|| {
            Proposition::memory_loadable(
                top.memory(),
                top.memory_point(),
                base.clone(),
                crate::kernel::StoredMachineTerm::from(4),
                false,
            )
        });
        let Proposition::MemoryLoadable { memory, .. } = &fact else {
            unreachable!()
        };
        assert_eq!(memory, entry.memory(), "{size} views");
        work.push(units);
    }
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
fn a_clause_identity_lookup_ignores_other_clauses_with_equal_bodies() {
    // Every other clause is written as the registered body, the case a
    // comparison against registered bodies would have to visit.
    for clauses in [16_usize, 64, 256, 1024] {
        let function = super::super::predicate_unfolding_clause_tests::function_with_body_copies(
            clauses,
            clauses - 1,
        );
        let ((written, registered), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                (
                    function.ensure_unfolding(0).is_some(),
                    function
                        .ensure_unfolding(clauses - 1)
                        .map(PredicateUnfolding::clause),
                )
            });
        assert!(!written);
        assert_eq!(registered, Some(PredicateClause::Ensure(clauses - 1)));
        assert_eq!(work, 2, "{clauses} clauses: {work} work");
    }
}

/// Selecting any payload pays for the constructor's indexed type lookup.
/// Neither an empty arm nor an unknown discriminant licenses its siblings.
#[test]
fn selecting_an_owned_payload_ignores_unrelated_variants() {
    let mut baseline = None;
    const REPETITIONS: usize = 16;
    for size in [8usize, 64, 512] {
        let _session = VerificationSession::enter();
        let variants = (0..size)
            .map(|i| AlgebraicVariantType {
                name: format!("Arm{i}"),
                fields: vec![AlgebraicValueType::Program(ProgramType::UInt32)],
            })
            .collect::<Vec<_>>();
        let ranges = variants
            .iter()
            .enumerate()
            .map(|(i, arm)| (arm.name.clone(), (i, if i == size - 1 { i } else { i + 1 })))
            .collect();
        let arms = ProgramResourceArms::new(0, ranges);
        let ty = AlgebraicType::with_imports("Many".into(), vec![], variants.into(), []).unwrap();
        let argument = |root| {
            ResourceFieldValues::from_stored([StoredResourceField::from_program(
                ExecutionValue::Shared(KernelTerm::program_parameter(root)),
            )])
        };
        let known = |i| {
            argument(
                KernelConstructor::fixture(
                    ty.clone(),
                    format!("Arm{i}"),
                    vec![crate::kernel::test_terms::uint32_literal(42)],
                )
                .into_term(),
            )
        };
        let first = known(0);
        let last = known(size - 2);
        let empty = known(size - 1);
        let unknown = argument(KernelTerm::variable(
            KernelType::Algebraic(ty.clone()),
            Variable(10993800),
        ));
        let assumptions = crate::kernel::PureFactContext::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..REPETITIONS {
                assert_eq!(arms.select(&first, &assumptions), Some(0..1));
                assert_eq!(arms.select(&last, &assumptions), Some(size - 2..size - 1));
                assert_eq!(arms.select(&empty, &assumptions), Some(size - 1..size - 1));
                assert_eq!(arms.select(&unknown, &assumptions), None);
            }
        });
        assert!(work >= 4 * REPETITIONS);
        // The three constructor operands each pay one comparison per
        // additional level in AlgebraicType::variant_index. No other step
        // should grow with the number of unrelated arms.
        let extra_levels = (size.ilog2() - 8usize.ilog2()) as usize;
        let bound = *baseline.get_or_insert(work) + 3 * REPETITIONS * extra_levels;
        assert!(work <= bound, "{size} variants: {work} work, limit {bound}");
    }
}
