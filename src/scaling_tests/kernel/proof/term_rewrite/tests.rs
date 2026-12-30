use crate::kernel::test_terms as roots;
// Scaling tests of `src/kernel/proof/term_rewrite.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{
    binary, binary_root, int32_literal, int32_range_fold, int32_value, int32_var, int64_literal,
    integer_observation, integer_to_machine, legacy_cast, machine_if, read_word, retained_int32,
    root_condition, scale_int32_root, scaled_int32_root, scaled_int64_root, shared_machine,
    uint64_literal,
};

#[test]
fn rewriting_an_algebraic_leaf_collapses_equal_arms_in_one_pass() {
    let _session = VerificationSession::enter();
    let mut leaf = KernelMatch::test_scrutinee(vec![]);
    let mut import = KernelTermImport::default();
    let x = import.algebraic(&leaf);
    leaf.node = AlgebraicTermNode::Variable(Variable(991901));
    let y = KernelTermImport::default().algebraic(&leaf);
    let from = StoredAlgebraicTerm::from_root(x.clone()).unwrap();
    let to = StoredAlgebraicTerm::from_root(y.clone()).unwrap();
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        let mut root = x.clone();
        for i in 0..size {
            let guard = roots::conditions::int32_equal(
                roots::int32_variable(992000 + i),
                roots::int32_literal(0),
            );
            root =
                KernelTerm::written_conditional([guard.kernel_operand(), y.clone(), root]).unwrap();
        }
        let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_stored_algebraic(&from, &to).rewrite_operand(&root)
        });
        assert_eq!(result, Some(y.clone()));
        work.push(cost);
    }
    assert!(
        work[0] > 0 && work.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{work:?}"
    );
}

#[test]
fn complete_word_cast_rewrite_uses_the_selected_cell_at_every_memory_size() {
    let _session = VerificationSession::enter();
    let cell = Address::symbolic(Variable(970_020));
    let other_cell = Address::symbolic(Variable(970_021));
    let null = Pointer::new(Address::null(), ProgramType::UInt64.ptr());
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        let mut memory = SymbolicMemory::new();
        for index in 0..size {
            memory = memory
                .with_block(format!("unrelated-word-{index}"), 8)
                .store(cell.clone(), ProgramValue::uint64_literal(index));
        }
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let from = read_word(point.clone(), cell.clone(), kind);
        let to = read_word(point.clone(), other_cell.clone(), kind);
        let cast = Pointer::from_read_at(
            Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&from))
                .unwrap(),
            ProgramType::UInt64.ptr(),
            &point,
            &cell,
        );
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits(&from_root, &to_replacement);
        let ([rewritten, untouched_null], units) =
            crate::instrumentation::measure_deterministic_work(|| {
                rewrite.rewrite_pointer_operands(cast.clone(), null.clone())
            });
        assert_eq!(
            rewritten.address(),
            &Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&to)).unwrap()
        );
        assert!(rewritten.same_provenance_as(&cast));
        assert_eq!(untouched_null, null);
        assert!(rewrite.replaced_anything());
        work.push(units);
    }
    assert!(work[2] <= work[0] + 8, "{work:?}");
}

#[test]
fn retained_contract_offset_rewrite_visits_shared_displacements_once() {
    let _session = VerificationSession::enter();
    let from = int32_var(Variable(970_008));
    let to = int32_var(Variable(970_009));
    let repeated = |index: &KernelTerm, depth| {
        let mut root = scaled_int32_root(index.clone(), 4).into_shared();
        for _ in 0..depth {
            root = KernelAddressOffset::Add([root.clone(), root])
                .into_shared()
                .unwrap();
        }
        root
    };
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let input = StoredPointerOffset::from_rewritten_root(repeated(&from, depth));
        let term = Term::PointerOffset(input.clone());
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits_checked(&from_root, &to_replacement);
        let (output, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite.term(&term));
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.changed);
        let Term::PointerOffset(output) = output else {
            unreachable!()
        };
        assert_eq!(output.root(), &repeated(&to, depth));
        assert!(!input.has_cached_native_offset());
        assert!(!output.has_cached_native_offset());
        samples.push(work);
    }
    assert!(samples[2] <= 20 * samples[0], "{samples:?}");
}

#[test]
fn full_pointer_alias_keeps_typed_constructor_fields_in_linear_work() {
    let class = crate::kernel::effective_type::CAccessClass::Struct(
        crate::kernel::effective_type::CStructClass::opaque("node"),
    );
    let from = Pointer::new(
        Address::symbolic(Variable(970_001)),
        ProgramType::struct_type("node").ptr(),
    );
    let to = Pointer::new(
        Address::symbolic(Variable(970_002)),
        ProgramType::struct_type("node").ptr(),
    );
    let typed = from.clone().with_object_class(Some(class.clone()));
    let mut work = Vec::new();
    for size in [16usize, 64, 256] {
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Node".into(),
            fields: vec![
                AlgebraicValueType::ObjectPointer(
                    ProgramType::struct_type("node").ptr(),
                    class.clone()
                );
                size
            ],
        }]
        .into();
        let value_type = AlgebraicValueType::application("TypedPointers".into(), vec![]);
        let input = Term::Algebraic(
            AlgebraicTerm {
                algebraic_type: AlgebraicType::test_definition(value_type, variants),
                node: AlgebraicTermNode::Constructor {
                    variant: "Node".into(),
                    fields: vec![
                        AlgebraicValue::Program(ProgramValue::Pointer(typed.clone()));
                        size
                    ],
                },
            }
            .into(),
        );
        let (actual, units) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_pointer_value_exact(&from, &to).term(&input)
        });
        let Term::Algebraic(actual) = actual else {
            panic!("constructor expected")
        };
        let fields = actual
            .old_form()
            .checked_constructor_fields()
            .expect("rewriting preserves the typed constructor");
        for field in fields {
            let AlgebraicValue::Program(ProgramValue::Pointer(pointer)) = field else {
                panic!("pointer field expected")
            };
            assert_eq!(pointer.address(), to.address());
            assert_eq!(pointer.provenance(), to.provenance());
            assert!(pointer.supports_object_class(&class));
        }
        work.push(units);
    }
    assert!(work[0] > 0);
    assert!(
        work[1] <= work[0] * 5 && work[2] <= work[0] * 20,
        "{work:?}"
    );

    // A cast's declared class is not checked evidence to transport.
    let unchecked =
        ProgramValue::Pointer(from.clone().with_declared_object_class(Some(class.clone())));
    let ProgramValue::Pointer(actual) =
        TermRewrite::for_pointer_value_exact(&from, &to).value(&unchecked)
    else {
        panic!("pointer expected")
    };
    assert!(!actual.supports_object_class(&class));

    // Numeric equality cannot replace the original object's provenance.
    let ProgramValue::Pointer(actual) =
        TermRewrite::for_pointer_exact(from.address(), to.address())
            .value(&ProgramValue::Pointer(typed.clone()))
    else {
        panic!("pointer expected")
    };
    assert_eq!(actual.provenance(), typed.provenance());
    assert_eq!(actual.bounds_owner(), typed.bounds_owner());
}

#[test]
fn nested_c_folds_and_adt_matches_reserve_actual_nodes_linearly() {
    let mut work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Case".into(),
            fields: vec![AlgebraicValueType::Program(ProgramType::Int32)],
        }]
        .into();
        let value_type = AlgebraicValueType::application("FoldMatch".into(), vec![]);
        let algebraic_type = AlgebraicType::test_definition(value_type, variants);
        let mut expression = IntegerTerm::constant_i64(0);
        for index in 0..depth {
            let binding = Variable(10_000 + index as u64);
            let accumulator = Variable(11_000 + index as u64);
            let item = Variable(12_000 + index as u64);
            let fold = int32_range_fold(
                accumulator,
                item,
                [
                    int32_literal(0),
                    int32_literal(2),
                    int32_literal(0),
                    int32_var(accumulator),
                ],
            );
            let observed = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                "observe_fold".into(),
                vec![PureFunctionArgument::from(int32_value(fold))],
            ));
            let body = IntegerTerm::Add(observed.into(), expression.into());
            expression = IntegerTerm::AlgebraicMatch {
                scrutinee: Box::new(AlgebraicTerm {
                    algebraic_type: algebraic_type.clone(),
                    node: AlgebraicTermNode::Variable(Variable(13_000 + index as u64)),
                }),
                arms: vec![AlgebraicIntegerMatchArm {
                    binding_names: Default::default(),
                    variant: "Case".into(),
                    bindings: vec![AlgebraicValue::Program(int32_value(
                        crate::kernel::StoredMachineTerm::variable(
                            crate::kernel::MachineIntegerType::Int32,
                            binding,
                        ),
                    ))],
                    body: body.into(),
                }],
            };
        }
        let (visits, measured) = crate::instrumentation::measure_deterministic_work(|| {
            let from = int32_var(Variable(90_000));
            let to = int32_literal(0);
            let from_root = (from).clone();
            let to_replacement = (to).clone();
            let mut rewrite = TermRewrite::for_bits(&from_root, &to_replacement);
            let _ = rewrite.term(&Term::Integer(expression.clone().into()));
            rewrite.visits
        });
        assert!(visits >= depth, "nested match traversal was skipped");
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3,
            "nested carrier reservation expanded superlinearly: {work:?}"
        );
    }
}

#[test]
fn registered_load_rewrite_keeps_branching_pointer_dag_compact() {
    use crate::kernel::test_terms::int32_index;
    let _session = VerificationSession::enter();
    let source = int32_var(Variable(3_104_000));
    let replacement = int32_literal(9);
    let mut work = Vec::new();
    let mut last_load = None;
    for depth in [8usize, 16, 32, 64] {
        let memory = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block(format!("branch-{depth}"), 64),
        );
        let block = format!("branch-{depth}");
        let mut load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &Address::new(
                AddressBase::Concrete(block.clone()),
                scaled_int32_root(source.clone(), 4),
            ),
            crate::kernel::LoadKind::Int32,
            4,
        );
        for _ in 0..depth {
            load = crate::kernel::eval::load_variable_for_exact_cell(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &Address::new(
                    AddressBase::Concrete(block.clone()),
                    AddressOffset::raw_add(
                        scaled_int32_root(int32_var(load), 4),
                        scaled_int32_root(int32_var(load), 4),
                    ),
                ),
                crate::kernel::LoadKind::Int32,
                4,
            );
        }
        let body = IntegerTerm::Machine(int32_index(int32_var(load)));
        let (output, measured) = crate::instrumentation::measure_deterministic_work(|| {
            let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
            rewrite.enable_registered_load_resolution();
            let output = rewrite.term(&Term::Integer(body.clone().into()));
            assert!(!rewrite.unsupported_integer_scope);
            assert!(!rewrite.integer_work_exhausted);
            output
        });
        let term_source_0 @ Term::Integer(_) = output else {
            panic!("registered load carrier changed shape")
        };
        let (Some(IntegerTerm::Machine(machine)),) = (term_source_0.integer_native(),) else {
            panic!("registered load carrier changed shape")
        };
        assert!(!machine.has_boxed_operand());
        let (retained_state, pointer, kind) =
            machine.operand_view().read().expect("structural read");
        assert_eq!(kind, crate::kernel::LoadKind::Int32);
        assert_ne!(
            pointer,
            &crate::kernel::eval::registered_load_for_variable(&load)
                .unwrap()
                .1
        );
        assert_eq!(&retained_state, &memory);
        let indices = pointer.offset.scaled_operands();
        assert_eq!(indices.len(), 2);
        for value in indices {
            let (state, _, kind) = value.operand_view().read().expect("nested load");
            assert_eq!(state, memory);
            assert_eq!(kind, LoadKind::Int32);
            assert!(!value.has_boxed_operand());
        }
        last_load = Some(load);
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3 + 64,
            "registered load DAG rewrite grew superlinearly: {work:?}"
        );
    }

    let load = last_load.expect("branching load was constructed");
    let mut cycle_rewrite = TermRewrite::for_bits_checked(&source, &replacement);
    cycle_rewrite.enable_registered_load_resolution();
    cycle_rewrite.registered_load_pointer_active.insert(load);
    let _ = cycle_rewrite.shared_machine_operand(&int32_var(load));
    assert_eq!(
        cycle_rewrite.refusal(),
        Some(RewriteRefusal::UnsupportedScope)
    );
}

#[test]
fn typed_integer_iota_consumes_the_shared_budget_before_deep_walk() {
    let limits = crate::instrumentation::TacticWorkLimits {
        simple: 8,
        smart: 8,
        control: 8,
    };
    let tactic = crate::instrumentation::TacticEvent {
        source_tactic_path: None,
        claim: "integer.typed_iota_budget".into(),
        tactic_index: 0,
        tactic_name: "typed_iota_budget".into(),
        class: "simple".into(),
        statement_index: 0,
        source_index: 0,
    };
    let mut measured_work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let scrutinee_variable = Variable(9960);
        let binding = Variable(9961);
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Wrapped".into(),
            fields: vec![AlgebraicValueType::Integer],
        }]
        .into();
        let value_type = AlgebraicValueType::application("BudgetMatch".into(), vec![]);
        let algebraic_type = AlgebraicType::test_definition(value_type, variants);
        let mut body = IntegerTerm::var(binding);
        for _ in 0..depth {
            body = IntegerTerm::Add(body.into(), IntegerTerm::constant_i64(1).into());
        }
        let input = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(AlgebraicTerm {
                algebraic_type: algebraic_type.clone(),
                node: AlgebraicTermNode::Variable(scrutinee_variable),
            }),
            arms: vec![AlgebraicIntegerMatchArm {
                binding_names: Default::default(),
                variant: "Wrapped".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::var(binding))],
                body: body.into(),
            }],
        };
        let constructor = AlgebraicTerm {
            algebraic_type,
            node: AlgebraicTermNode::Constructor {
                variant: "Wrapped".into(),
                fields: vec![AlgebraicValue::Integer(IntegerTerm::constant_i64(7))],
            },
        };
        let program_replacements = BTreeMap::new();
        let integer_replacements = BTreeMap::new();
        let mut algebraic_replacements = BTreeMap::new();
        algebraic_replacements.insert(scrutinee_variable, constructor);
        let ((output, exhausted, visits, work), events) =
            crate::instrumentation::with_tactic_work_limits(limits, || {
                crate::instrumentation::collect(|| {
                    crate::instrumentation::emit(
                        crate::instrumentation::VerificationEvent::TacticStarted(tactic.clone()),
                    );
                    let mut rewrite = TermRewrite::for_typed_variables(
                        &program_replacements,
                        &integer_replacements,
                        &algebraic_replacements,
                    );
                    let (output, work) = crate::instrumentation::measure_deterministic_work(|| {
                        rewrite.integer(&input)
                    });
                    let result = (output, rewrite.integer_work_exhausted, rewrite.visits, work);
                    crate::instrumentation::emit(
                        crate::instrumentation::VerificationEvent::TacticFailed(tactic.clone()),
                    );
                    result
                })
            });
        assert!(exhausted, "typed iota must consume the enclosing budget");
        assert!(visits <= 16, "typed iota continued after budget exhaustion");
        assert!(work <= 16, "collector work ignored the enclosing budget");
        assert!(matches!(output, IntegerTerm::AlgebraicMatch { .. }));
        assert!(events.iter().any(|event| matches!(
            event,
            crate::instrumentation::VerificationEvent::TacticWorkBudgetExceeded { .. }
        )));
        measured_work.push(work);
    }
    assert!(measured_work.windows(2).all(|pair| pair[1] <= 16));
}

#[test]
fn integer_fold_rewrite_shared_wrappers_charge_linear_work() {
    let source = Variable(1_040);
    let accumulator = Variable(1_041);
    let item = Variable(1_042);
    let mut samples = Vec::new();
    for depth in [8, 16, 32, 64] {
        let mut common = IntegerTerm::var(Variable(1_043));
        for _ in 0..depth {
            let child: SharedIntegerTerm = common.into();
            common = IntegerTerm::Add(child.clone(), child);
        }
        let shared_body: SharedIntegerTerm = common.into();
        let make_fold = |initial| {
            IntegerTerm::range_fold(
                crate::kernel::IntegerRangeFoldIndex::Integer {
                    start: IntegerTerm::constant_i64(0).into(),
                    end: IntegerTerm::constant_i64(1).into(),
                },
                IntegerTerm::constant_i64(initial),
                accumulator,
                item,
                shared_body.as_ref().clone(),
            )
        };
        let root = IntegerTerm::Add(make_fold(0).into(), make_fold(1).into());
        let renamings = BTreeMap::new();
        let replacement = IntegerTerm::constant_i64(7);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut rewrite =
                TermRewrite::for_integer_variables(source, &replacement, false, &renamings);
            rewrite.term(&Term::Integer(root.into()))
        });
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3,
            "shared fold rewrite work grew superlinearly: {samples:?}"
        );
    }
}

#[test]
fn integer_fold_nested_capture_and_nocapture_work_scales_linearly() {
    fn integer_index_fold(body: IntegerTerm, accumulator: Variable, item: Variable) -> IntegerTerm {
        IntegerTerm::range_fold(
            crate::kernel::IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(1).into(),
            },
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            body,
        )
    }

    fn int32_index_fold(body: IntegerTerm, accumulator: Variable, item: Variable) -> IntegerTerm {
        IntegerTerm::range_fold(
            crate::kernel::IntegerRangeFoldIndex::Int32 {
                start: crate::kernel::SharedIntegerRangeEndpoint::from_shared(int32_literal(0))
                    .unwrap(),
                end: crate::kernel::SharedIntegerRangeEndpoint::from_shared(int32_literal(1))
                    .unwrap(),
            },
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            body,
        )
    }

    let depths = [8, 16, 32, 64];
    let source = Variable(2_100_000);
    let replacement = IntegerTerm::constant_i64(7);
    let mut nocapture_work = Vec::new();
    for depth in depths {
        let mut nested = IntegerTerm::var(source);
        for level in 0..depth {
            let accumulator = Variable(2_100_100 + level as u64 * 2);
            let item = Variable(2_100_101 + level as u64 * 2);
            nested = integer_index_fold(
                IntegerTerm::add(nested, IntegerTerm::var(accumulator)),
                accumulator,
                item,
            );
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let renamings = BTreeMap::new();
            let mut rewrite =
                TermRewrite::for_integer_variables(source, &replacement, false, &renamings);
            let result = rewrite.term(&Term::Integer(nested.into()));
            (
                result,
                rewrite.unsupported_integer_scope,
                rewrite.integer_work_exhausted,
            )
        });
        assert!(!result.1 && !result.2);
        let Term::Integer(result) = result.0 else {
            unreachable!()
        };
        let mut free = std::collections::BTreeSet::new();
        crate::kernel::prelude::collect_integer_free_variables(result.old_form(), &mut free);
        assert!(!free.contains(&source));
        nocapture_work.push(work);
    }

    let integer_source = Variable(2_101_000);
    let integer_accumulator = Variable(2_101_001);
    let program_item = Variable(2_101_002);
    let mut integer_to_c_work = Vec::new();
    for depth in depths {
        let mut nested = IntegerTerm::var(integer_source);
        for _ in 0..depth {
            nested = int32_index_fold(
                IntegerTerm::add(nested, IntegerTerm::var(integer_accumulator)),
                integer_accumulator,
                program_item,
            );
        }
        let mut integer_to_c_replacement = IntegerTerm::var(integer_accumulator);
        for _ in 0..depth {
            integer_to_c_replacement = IntegerTerm::add(
                integer_to_c_replacement,
                IntegerTerm::Machine(shared_machine(
                    crate::kernel::MachineIntegerType::Int32,
                    int32_var(program_item),
                )),
            );
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let renamings = BTreeMap::new();
            let mut rewrite = TermRewrite::for_integer_variables(
                integer_source,
                &integer_to_c_replacement,
                false,
                &renamings,
            );
            let result = rewrite.term(&Term::Integer(nested.into()));
            (
                result,
                rewrite.unsupported_integer_scope,
                rewrite.integer_work_exhausted,
            )
        });
        assert!(!result.1 && !result.2);
        let Term::Integer(result) = result.0 else {
            unreachable!()
        };
        let IntegerTerm::RangeFold {
            accumulator: fresh_accumulator,
            item: fresh_item,
            ..
        } = result.old_form()
        else {
            unreachable!()
        };
        assert_ne!(*fresh_accumulator, integer_accumulator);
        assert_ne!(*fresh_item, program_item);
        let mut free_integer = std::collections::BTreeSet::new();
        crate::kernel::prelude::collect_integer_free_variables(
            result.old_form(),
            &mut free_integer,
        );
        assert!(free_integer.contains(&integer_accumulator));
        let mut free_c = std::collections::BTreeSet::new();
        crate::kernel::prelude::collect_integer_capture_bitvector_variables(
            result.old_form(),
            &mut free_c,
        );
        assert!(free_c.contains(&program_item));
        integer_to_c_work.push(work);
    }

    let c_source = Variable(2_102_000);
    let c_accumulator = Variable(2_102_001);
    let integer_item = Variable(2_102_002);
    let mut c_to_integer_work = Vec::new();
    for depth in depths {
        let mut nested = IntegerTerm::Machine(shared_machine(
            crate::kernel::MachineIntegerType::Int32,
            int32_var(c_source),
        ));
        for _ in 0..depth {
            nested = integer_index_fold(
                IntegerTerm::add(nested, IntegerTerm::var(c_accumulator)),
                c_accumulator,
                integer_item,
            );
        }
        let mut replacement_value = IntegerTerm::var(c_accumulator);
        for _ in 0..depth {
            replacement_value = IntegerTerm::add(replacement_value, IntegerTerm::constant_i64(1));
        }
        let c_to_integer_replacement = integer_to_machine(
            crate::kernel::MachineIntegerType::Int32,
            SharedIntegerTerm::from(replacement_value),
        );
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let source_term = int32_var(c_source);
            let source_term_root = (source_term).clone();
            let c_to_integer_replacement_root = (c_to_integer_replacement).clone();
            let mut rewrite =
                TermRewrite::for_bits(&source_term_root, &c_to_integer_replacement_root);
            let result = rewrite.term(&Term::Integer(nested.into()));
            (
                result,
                rewrite.unsupported_integer_scope,
                rewrite.integer_work_exhausted,
            )
        });
        assert!(!result.1 && !result.2);
        let Term::Integer(result) = result.0 else {
            unreachable!()
        };
        let IntegerTerm::RangeFold {
            accumulator: fresh_accumulator,
            ..
        } = result.old_form()
        else {
            unreachable!()
        };
        assert_ne!(*fresh_accumulator, c_accumulator);
        let mut free_integer = std::collections::BTreeSet::new();
        crate::kernel::prelude::collect_integer_free_variables(
            result.old_form(),
            &mut free_integer,
        );
        assert!(free_integer.contains(&c_accumulator));
        c_to_integer_work.push(work);
    }

    for samples in [nocapture_work, integer_to_c_work, c_to_integer_work] {
        for pair in samples.windows(2) {
            assert!(
                pair[1] <= pair[0] * 4,
                "nested fold rewrite work grew superlinearly: {samples:?}"
            );
        }
    }
}

#[test]
fn checked_fold_collectors_bound_mixed_carrier_payloads_and_opaque_states() {
    fn integer_index_fold(body: IntegerTerm, accumulator: Variable, item: Variable) -> IntegerTerm {
        IntegerTerm::range_fold(
            crate::kernel::IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(1).into(),
            },
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            body,
        )
    }

    fn int32_index_fold(body: IntegerTerm, accumulator: Variable, item: Variable) -> IntegerTerm {
        IntegerTerm::range_fold(
            crate::kernel::IntegerRangeFoldIndex::Int32 {
                start: crate::kernel::SharedIntegerRangeEndpoint::from_shared(int32_literal(0))
                    .unwrap(),
                end: crate::kernel::SharedIntegerRangeEndpoint::from_shared(int32_literal(1))
                    .unwrap(),
            },
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            body,
        )
    }

    fn memory_state_identity(depth: usize) -> crate::kernel::SharedMemory {
        let block = AddressBase::Concrete("checked-fold-opaque".into());
        let mut memory = SymbolicMemory::new().with_block(block.clone(), depth as u32 + 1);
        for offset in 0..depth {
            memory = memory.store(
                Address::new(block.clone(), AddressOffset::constant(offset as i64)),
                crate::kernel::test_terms::int32_literal_value(offset as u32),
            );
        }
        crate::kernel::intern_memory(memory)
    }

    // SymbolicMemory states are opaque to lexical collection. Keep the
    // expression and its carrier payload fixed while changing only the
    // state size; the checked rewrite work must stay unchanged.
    let fixed_source = Variable(3_010_000);
    let fixed_accumulator = Variable(3_010_001);
    let fixed_item = Variable(3_010_002);
    let mut fixed_body = IntegerTerm::var(fixed_source);
    for _ in 0..16 {
        fixed_body = int32_index_fold(
            IntegerTerm::add(fixed_body, IntegerTerm::var(fixed_accumulator)),
            fixed_accumulator,
            fixed_item,
        );
    }
    let fixed_body = Term::Integer(fixed_body.into());
    let rewrite_fixed_body = |replacement: &IntegerTerm| {
        with_checked_simple_budget(1_000_000, || {
            let renamings = BTreeMap::new();
            let mut rewrite =
                TermRewrite::for_integer_variables(fixed_source, replacement, false, &renamings);
            let output = rewrite.term(&fixed_body);
            (
                rewrite.unsupported_integer_scope,
                rewrite.integer_work_exhausted,
                output,
            )
        })
    };
    let mut state_work = Vec::new();
    for state_size in [0usize, 256] {
        let memory = memory_state_identity(state_size);
        let pointer = Address::new(
            AddressBase::Concrete("checked-fold-opaque".into()),
            AddressOffset::constant(0),
        );
        let replacement_payload = read_word(
            ProgramPoint::at(&memory),
            Box::new(pointer),
            crate::kernel::LoadKind::Int32,
        );
        let replacement = IntegerTerm::Machine(shared_machine(
            crate::kernel::MachineIntegerType::Int32,
            replacement_payload,
        ));
        // Keep both checks in the same selected-expression cache state.
        // Each rewrite still starts with new lexical collection and scope maps.
        let prepared = rewrite_fixed_body(&replacement);
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite_fixed_body(&replacement));
        assert_eq!(result, prepared);
        assert!(!result.0 && !result.1);
        assert!(matches!(result.2, Term::Integer(_)));
        state_work.push(work);
    }
    assert_eq!(state_work[0], state_work[1]);

    let mut integer_to_c_work = Vec::new();
    let mut c_to_integer_work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let memory = memory_state_identity(depth);
        let pointer = Address::new(
            AddressBase::Concrete("checked-fold-opaque".into()),
            AddressOffset::constant(0),
        );
        let integer_source = Variable(3_000_000 + depth as u64);
        let mut int32_body = IntegerTerm::var(integer_source);
        let mut integer_accumulators = Vec::new();
        let mut c_items = Vec::new();
        for level in 0..depth {
            let accumulator = Variable(3_001_000 + level as u64 * 2);
            let item = Variable(3_001_001 + level as u64 * 2);
            integer_accumulators.push(accumulator);
            c_items.push(item);
            int32_body = int32_index_fold(
                IntegerTerm::add(int32_body, IntegerTerm::var(accumulator)),
                accumulator,
                item,
            );
        }
        let integer_capture = *integer_accumulators.last().unwrap();
        let c_capture = *c_items.last().unwrap();
        let mut mixed_c_payload = read_word(
            ProgramPoint::at(&memory),
            Box::new(pointer.clone()),
            crate::kernel::LoadKind::Int32,
        );
        for _ in 0..depth {
            mixed_c_payload = binary_root!(
                Int32,
                Add,
                mixed_c_payload,
                integer_to_machine(
                    crate::kernel::MachineIntegerType::Int32,
                    SharedIntegerTerm::from(IntegerTerm::var(integer_capture))
                ),
            );
            mixed_c_payload = binary_root!(Int32, Add, mixed_c_payload, int32_var(c_capture),);
        }
        let integer_to_c_replacement = IntegerTerm::Machine(shared_machine(
            crate::kernel::MachineIntegerType::Int32,
            mixed_c_payload.clone(),
        ));
        let (result, work, attempts) = {
            let _collection_scope = crate::instrumentation::CheckedCollectionScope::new();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                with_checked_simple_budget(10, || {
                    let renamings = BTreeMap::new();
                    let mut rewrite = TermRewrite::for_integer_variables(
                        integer_source,
                        &integer_to_c_replacement,
                        false,
                        &renamings,
                    );
                    let output = rewrite.term(&Term::Integer(int32_body.clone().into()));
                    (rewrite.integer_work_exhausted, output)
                })
            });
            let attempts = crate::instrumentation::checked_collection_attempts();
            (result, work, attempts)
        };
        assert!(result.0, "low checked budget unexpectedly completed");
        assert!(
            attempts <= 32,
            "collector kept attempting siblings: {attempts}"
        );
        assert!(
            work <= 64,
            "collector kept charging after exhaustion: {work}"
        );

        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            with_checked_simple_budget(1_000_000, || {
                let renamings = BTreeMap::new();
                let mut rewrite = TermRewrite::for_integer_variables(
                    integer_source,
                    &integer_to_c_replacement,
                    false,
                    &renamings,
                );
                let output = rewrite.term(&Term::Integer(int32_body.clone().into()));
                (
                    rewrite.unsupported_integer_scope,
                    rewrite.integer_work_exhausted,
                    output,
                )
            })
        });
        assert!(!result.0 && !result.1);
        let Term::Integer(output) = result.2 else {
            unreachable!()
        };
        let mut free_c = std::collections::BTreeSet::new();
        crate::kernel::prelude::collect_integer_capture_bitvector_variables(
            output.old_form(),
            &mut free_c,
        );
        assert!(!free_c.contains(&integer_source));
        integer_to_c_work.push(work);

        let c_source = Variable(3_002_000 + depth as u64);
        let mut c_to_integer_body = IntegerTerm::Machine(shared_machine(
            crate::kernel::MachineIntegerType::Int32,
            int32_var(c_source),
        ));
        let mut math_accumulators = Vec::new();
        let mut mixed_c_items = Vec::new();
        for level in 0..depth {
            if level % 2 == 0 {
                let accumulator = Variable(3_003_000 + level as u64 * 2);
                let item = Variable(3_003_001 + level as u64 * 2);
                math_accumulators.push(accumulator);
                c_to_integer_body = integer_index_fold(c_to_integer_body, accumulator, item);
            } else {
                let accumulator = Variable(3_004_000 + level as u64 * 2);
                let item = Variable(3_004_001 + level as u64 * 2);
                mixed_c_items.push(item);
                c_to_integer_body = int32_index_fold(c_to_integer_body, accumulator, item);
            }
        }
        let math_capture = *math_accumulators.last().unwrap();
        let c_item_capture = *mixed_c_items.last().unwrap();
        let mut c_replacement = read_word(
            ProgramPoint::at(&memory),
            Box::new(pointer),
            crate::kernel::LoadKind::Int32,
        );
        for _ in 0..depth {
            c_replacement = binary_root!(
                Int32,
                Add,
                c_replacement,
                integer_to_machine(
                    crate::kernel::MachineIntegerType::Int32,
                    SharedIntegerTerm::from(IntegerTerm::var(math_capture))
                ),
            );
            c_replacement = binary_root!(Int32, Add, c_replacement, int32_var(c_item_capture),);
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            with_checked_simple_budget(1_000_000, || {
                let source = int32_var(c_source);
                let source_root = (source).clone();
                let c_replacement_root = (c_replacement).clone();
                let mut rewrite = TermRewrite::for_bits_checked(&source_root, &c_replacement_root);
                let output = rewrite.term(&Term::Integer(c_to_integer_body.clone().into()));
                (
                    rewrite.unsupported_integer_scope,
                    rewrite.integer_work_exhausted,
                    output,
                )
            })
        });
        assert!(!result.0 && !result.1);
        let Term::Integer(output) = result.2 else {
            unreachable!()
        };
        let mut free_c = std::collections::BTreeSet::new();
        crate::kernel::prelude::collect_integer_capture_bitvector_variables(
            output.old_form(),
            &mut free_c,
        );
        assert!(!free_c.contains(&c_source));
        c_to_integer_work.push(work);
    }
    for samples in [integer_to_c_work, c_to_integer_work] {
        for pair in samples.windows(2) {
            assert!(
                pair[1] <= pair[0] * 8 + 64,
                "checked collector work grew too quickly: {samples:?}"
            );
        }
    }
}

#[test]
fn checked_substitution_collector_reuses_registered_load_dag() {
    let source = Variable(3_104_000);
    let mut work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("array", 16));
        let leaf_pointer = Address::new(
            AddressBase::Concrete("array".into()),
            scaled_int32_root(
                integer_to_machine(
                    MachineIntegerType::Int32,
                    SharedIntegerTerm::from(IntegerTerm::var(source)),
                ),
                4,
            ),
        );
        let mut load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &leaf_pointer,
            crate::kernel::LoadKind::Int32,
            4,
        );
        for _ in 0..depth {
            load = crate::kernel::eval::load_variable_for_exact_cell(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &Address::new(
                    AddressBase::Concrete("array".into()),
                    AddressOffset::variable(load),
                ),
                crate::kernel::LoadKind::Int32,
                4,
            );
        }
        let atom = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: memory.as_ref().clone(),
            base: Address::new(
                AddressBase::Concrete("array".into()),
                AddressOffset::variable(load),
            ),
            bytes: crate::kernel::StoredMachineTerm::from(4),
            wide: false,
        };
        let mut proposition = atom.clone();
        for _ in 0..depth {
            proposition = Proposition::And(Box::new(proposition), Box::new(atom.clone()));
        }
        let ((contains_source, nodes, exhausted), measured) =
            crate::instrumentation::measure_deterministic_work(|| {
                let mut collector = IntegerSubstitutionVariableCollector::checked();
                collector.collect(&proposition);
                (
                    collector.carriers.integer.contains(&source),
                    collector.carriers.nodes,
                    collector.exhausted(),
                )
            });
        assert!(
            contains_source,
            "registered pointer carrier was not collected"
        );
        assert!(!exhausted, "collector exhausted at depth {depth}");
        assert!(nodes > depth, "collector skipped the selected pointer DAG");
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3,
            "registered-load collector expanded a shared DAG: {work:?}"
        );
    }
}

#[test]
fn native_unsigned_offset_projection_checks_full_width_bounds_and_scopes() {
    let index = int32_var(Variable(989_100));
    let native = scaled_int64_root(index.clone(), 4, true);
    let narrow = scaled_int32_root(
        legacy_cast(
            crate::kernel::MachineCastSpelling::UInt32From64,
            index.clone(),
        ),
        4,
    );
    let bound = root_condition::uint64_less_equal(index.clone(), uint64_literal(1_073_741_823));
    let projection = |condition: StoredConditionTerm, truth| {
        let conditions = HashMap::new();
        let logical = HashMap::from([(condition, truth)]);
        let mut rewrite = TermRewrite::for_decided_guards(&conditions, &logical);
        let result = rewrite.offset(&native.clone());
        assert!(rewrite.refusal().is_none());
        result
    };
    for (condition, truth) in [
        (bound.clone(), true),
        (
            root_condition::uint64_less_than(index.clone(), uint64_literal(1_073_741_824)),
            true,
        ),
        (
            root_condition::uint64_greater_equal(uint64_literal(1_073_741_823), index.clone()),
            true,
        ),
        (
            root_condition::uint64_greater_than(index.clone(), uint64_literal(1_073_741_823)),
            false,
        ),
        (
            root_condition::uint64_greater_equal(index.clone(), uint64_literal(1_073_741_824)),
            false,
        ),
    ] {
        assert_eq!(projection(condition, truth), narrow);
    }
    for (condition, truth) in [
        (bound.clone(), false),
        (
            root_condition::signed_less_equal(
                legacy_cast(
                    crate::kernel::MachineCastSpelling::UInt32From64,
                    index.clone(),
                ),
                int32_literal(1_073_741_823),
            ),
            true,
        ),
        (
            root_condition::int64_signed_less_equal(index.clone(), int64_literal(1_073_741_823)),
            true,
        ),
        (
            root_condition::uint64_less_equal(index.clone(), uint64_literal(1u64 << 32)),
            true,
        ),
        (
            root_condition::uint64_less_than(index.clone(), uint64_literal(0)),
            true,
        ),
        (
            root_condition::uint64_equal(index.clone(), uint64_literal(1u64 << 32)),
            true,
        ),
    ] {
        assert_eq!(projection(condition, truth), native);
    }
    let empty = HashMap::new();
    let conditions = HashMap::from([(bound.clone(), true)]);
    let signed = scaled_int64_root(index.clone(), 4, false);
    let mut rewrite = TermRewrite::for_decided_guards(&empty, &conditions);
    assert_eq!(rewrite.offset(&signed.clone()), signed);
    let binder = crate::kernel::quantifiers::test_forall(
        Default::default(),
        Variable(989_100),
        Sort::ProgramInteger(MachineIntegerType::UInt64),
        Proposition::condition_is(
            StoredConditionTerm::address_offset_equal(&native.clone(), &narrow.clone()),
            true,
        ),
    );
    assert_eq!(rewrite.proposition(&binder).unwrap(), binder);
    assert!(rewrite.refusal().is_none());
    let goal = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(&native.clone(), &narrow),
        true,
    );
    let premise = Proposition::condition_is(bound, true);
    let facts = crate::kernel::proof::PureFactStore::from_ordered(std::slice::from_ref(&premise));
    assert!(
        crate::kernel::proof::fact_reasoning::normalize_using_conditions(
            &goal,
            std::slice::from_ref(&premise),
            &facts
        )
        .is_ok()
    );
    assert!(
        crate::kernel::proof::fact_reasoning::normalize_using_conditions(
            &goal,
            &[premise],
            &crate::kernel::proof::PureFactStore::from_ordered(&[])
        )
        .is_err()
    );
    let mut costs = Vec::new();
    let mut preparation_overheads = Vec::new();
    for size in [0, 8, 64, 512] {
        let mut explicit = conditions.clone();
        for offset in 0..size {
            explicit.insert(
                root_condition::uint64_less_equal(
                    int32_var(Variable(990_000 + offset)),
                    uint64_literal(123),
                ),
                true,
            );
        }
        let (mut rewrite, prep) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_decided_guards(&empty, &explicit)
        });
        assert_eq!(prep, 0, "scalar rewrites do not prepare pointer bounds");
        let (_, pointer_prep) = crate::instrumentation::measure_deterministic_work(|| {
            assert_ne!(rewrite.offset(&native.clone()), native);
        });
        assert!(pointer_prep > size as usize);
        preparation_overheads.push(pointer_prep - size as usize);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..64 {
                assert_ne!(rewrite.offset(&native.clone()), native);
            }
        });
        assert!(rewrite.refusal().is_none());
        costs.push(work);
    }
    assert!(
        preparation_overheads
            .iter()
            .all(|cost| *cost == preparation_overheads[0]),
        "pointer-bound preparation must charge one pass over explicit premises: {preparation_overheads:?}"
    );
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

fn generic_read_alias_rewrite_work(count: u64, unrelated: u64, warm: bool) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let parameter = TypeParameterName::intern("GenericRewriteScalingT");
    let stored = ProgramValue::Parameter(Box::new(AlgebraicTerm {
        algebraic_type: parameter.algebraic_type(),
        node: AlgebraicTermNode::Variable(Variable(996_030)),
    }));
    let mut memory = SymbolicMemory::new();
    for index in 0..=unrelated {
        memory = memory.store(
            Address::new(
                AddressBase::Heap(996_100 + index),
                AddressOffset::constant(0),
            ),
            stored.clone(),
        );
    }
    let memory = crate::kernel::intern_memory(memory);
    let from = Pointer::new(
        Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0)),
        ProgramType::Int32.ptr(),
    );
    let read = AlgebraicTermNode::parameter_load_unsited(
        memory.clone(),
        from.address().clone(),
        parameter,
    );
    // Catch up the input's pointer-reachable index once for the warm-query
    // axis. Every measured alias is still fresh. The cold axis below charges
    // this initial delta as well and grows cells and queries together.
    if warm {
        let _ = AlgebraicTermNode::parameter_load_unsited(
            memory.clone(),
            Address::symbolic(Variable(998_000)),
            parameter,
        );
    }
    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
        for index in 0..count {
            let to = Pointer::new(
                Address::symbolic(Variable(997_000 + index)),
                ProgramType::Int32.ptr(),
            );
            let rewritten = TermRewrite::for_pointer_value_exact(&from, &to).value(&read);
            // The rewrite reads the new address; which version it names is
            // the read site's business, not this measurement's.
            let ProgramValue::Parameter(term) = &rewritten else {
                panic!("a generic read rewrites to a generic read: {rewritten:?}");
            };
            assert!(matches!(
                &term.node,
                AlgebraicTermNode::MemoryLoad { pointer, .. } if **pointer == *to.address()
            ));
            assert_ne!(rewritten, stored);
        }
    });
    work
}

#[test]
fn generic_read_alias_rewrites_scale_with_selected_reads() {
    let samples = [8, 16, 32, 64].map(|count| generic_read_alias_rewrite_work(count, 16, false));
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn generic_read_alias_rewrites_ignore_caught_up_unrelated_cells() {
    let samples =
        [0, 16, 64, 256].map(|unrelated| generic_read_alias_rewrite_work(8, unrelated, true));
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn generic_read_alias_rewrites_keep_cold_total_work_linear() {
    let samples = [8, 16, 32, 64].map(|size| generic_read_alias_rewrite_work(size, size, false));
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 64),
        "{samples:?}"
    );
}

fn full_pointer_read_version_rewrite_work(count: u64, unrelated: u64) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let to = Pointer::new(
        Address::symbolic(Variable(997_500)),
        ProgramType::Int32.ptr().ptr(),
    );
    let stored = ProgramValue::pointer(Address::symbolic(Variable(997_501)));
    let mut memory = SymbolicMemory::new();
    for index in 0..unrelated {
        memory = memory.store(
            Address::symbolic(Variable(998_500 + index)),
            ProgramValue::Int32(retained_int32(int32_literal(7))),
        );
    }
    let memory = memory.store(to.address().clone(), stored.clone());
    let point = crate::kernel::ProgramPoint::starting_at(&memory);
    let inputs = (0..count)
        .map(|index| {
            let from = Pointer::new(
                Address::symbolic(Variable(999_500 + index)),
                ProgramType::Int32.ptr().ptr(),
            );
            let read =
                point.symbolic_pointer_version_load(from.address(), ProgramType::Int32.ptr());
            (from, read)
        })
        .collect::<Vec<_>>();
    let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
        inputs
            .iter()
            .map(|(from, read)| TermRewrite::for_pointer_value_exact(from, &to).value(read))
            .collect::<Vec<_>>()
    });
    let expected = point.symbolic_pointer_version_load(to.address(), ProgramType::Int32.ptr());
    assert_ne!(expected, stored);
    assert!(rewritten.iter().all(|value| *value == expected));
    work
}

#[test]
fn full_pointer_read_version_rewrites_scale_with_selected_reads() {
    let samples = [8, 16, 32, 64].map(|count| full_pointer_read_version_rewrite_work(count, 16));
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn full_pointer_read_version_rewrites_ignore_unrelated_cells() {
    let samples =
        [0, 16, 64, 256].map(|unrelated| full_pointer_read_version_rewrite_work(8, unrelated));
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

fn numeric_pointer_read_rewrite_work(
    depth: usize,
    repeats: usize,
    unrelated: u64,
    separate: bool,
) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let from = int32_var(Variable(997_020));
    let to = int32_var(Variable(997_021));
    let address = |index| Address::new(AddressBase::ExternalArgument, scale_int32_root(index, 8));
    let mut memory = SymbolicMemory::new();
    for index in 0..unrelated {
        memory = memory.store(
            Address::new(
                if separate {
                    AddressBase::Temporary(998_020 + index)
                } else {
                    AddressBase::Symbolic(Variable(998_020 + index))
                },
                AddressOffset::constant(0),
            ),
            ProgramValue::Int32(retained_int32(int32_literal(7))),
        );
    }
    let memory = memory.store(address(to.clone()), ProgramValue::pointer(Address::null()));
    let memory = crate::kernel::intern_memory(memory);
    let point = crate::kernel::ProgramPoint::starting_at(memory.memory());
    let mut input = address(from.clone());
    for _ in 0..depth {
        input = Address::loaded_value_at(&point, &input);
    }
    let input = ProgramValue::pointer(input);
    let (outputs, work) = crate::instrumentation::measure_deterministic_work(|| {
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits(&from_root, &to_replacement);
        (0..repeats)
            .map(|_| rewrite.value(&input))
            .collect::<Vec<_>>()
    });
    let mut expected = address(to);
    for _ in 0..depth {
        expected = Address::loaded_value_at(&point, &expected);
    }
    let expected = ProgramValue::pointer(expected);
    assert_ne!(expected, input);
    assert!(outputs.iter().all(|output| *output == expected));
    work
}

#[test]
fn numeric_pointer_read_rewrites_scale_with_nested_definitions() {
    let samples =
        [8, 16, 32, 64].map(|depth| numeric_pointer_read_rewrite_work(depth, 1, 16, false));
    assert!(samples[0] > 0);
    assert!(
        samples
            .windows(3)
            .all(|points| points[2] - points[1] <= 2 * (points[1] - points[0]) + 8),
        "{samples:?}"
    );
}

#[test]
fn numeric_pointer_read_rewrites_reuse_shared_definitions() {
    let samples =
        [1, 4, 16, 64].map(|repeats| numeric_pointer_read_rewrite_work(64, repeats, 16, false));
    assert!(samples[0] > 0);
    for (repeats, work) in [1, 4, 16, 64].into_iter().zip(samples) {
        assert!(work <= samples[0] + 16 * repeats, "{samples:?}");
    }
}

#[test]
fn numeric_pointer_read_rewrites_ignore_other_potential_alias_cells() {
    let samples =
        [0, 16, 64, 256].map(|unrelated| numeric_pointer_read_rewrite_work(8, 1, unrelated, false));
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn arithmetic_comparison_memos_are_bounded_and_session_local() {
    let mut cold_work = Vec::new();
    for size in [4usize, 16, 64] {
        let variable = int32_var(Variable(978_445));
        let mut expression = variable.clone();
        for _ in 0..size {
            expression = binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                expression,
                int32_literal(0),
            );
        }
        let goal =
            Proposition::condition_is(root_condition::int32_equal(expression, variable), true);
        let measure = || {
            crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::arithmetic_comparison_form(&goal)
            })
        };
        let first;
        {
            let _session = crate::kernel::VerificationSession::enter();
            assert!(
                with_checked_simple_budget(2, || crate::kernel::arithmetic_comparison_form(&goal))
                    .is_none()
            );
            // A budget refusal must not become a cached negative answer.
            first = measure();
            assert!(first.0.is_some());
            let warm = measure();
            assert_eq!(warm.0, first.0);
            assert!(warm.1 <= 2, "completed lookup should reuse the comparison");
        }
        {
            let _session = crate::kernel::VerificationSession::enter();
            let fresh = measure();
            assert_eq!(
                fresh, first,
                "prior verification must not warm the next one"
            );
        }
        cold_work.push(first.1);
    }
    assert!(cold_work[1] <= 4 * cold_work[0] + 32);
    assert!(cold_work[2] <= 4 * cold_work[1] + 32);
}

#[test]
fn stored_word_substitution_and_reservation_visit_shared_arithmetic_once() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let slice = Variable(982814);
        let count = slice.element_count();
        let format = MachineIntegerType::Int32;
        let mut root = KernelTerm::variable(KernelType::Program(format.program_type()), count);
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let word = Term::Bitvector32(
            StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).unwrap(),
        );
        let fact = Proposition::Predicate {
            name: "word".into(),
            arguments: vec![word.clone()],
        };
        let exports = KernelTermExport::machine_export_count();
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect(&fact);
        assert_eq!(
            collector.carriers.program_values,
            BTreeSet::from([slice, count])
        );
        assert!(!collector.exhausted());
        assert!(collector.carriers.nodes <= depth + 4);

        let from = int32_literal(0);
        let to = int32_literal(1);
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits_checked(&from_root, &to_replacement);
        let before = rewrite.collector_visits;
        rewrite.reserve_term_variables_once(&word);
        assert!(rewrite.reserved_variables.contains(&slice));
        assert!(rewrite.reserved_variables.contains(&count));
        assert_eq!(rewrite.collector_visits - before, depth + 1);
        assert_eq!(rewrite.refusal(), None);
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn sequence_carriers_visit_shared_concatenations_and_numeric_elements_once() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let input = Variable(982816);
        let mut word = KernelTerm::variable(KernelType::Program(ProgramType::Int32), input);
        for _ in 0..depth {
            word = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [word.clone(), word],
            );
        }
        let element_type = Some(ProgramType::Int32);
        let mut sequence = SequenceTerm::fixture(
            element_type,
            SequenceTermNode::Literal(SequenceValues::from_values([ExecutionValue::Shared(
                word.clone(),
            )])),
        );
        for _ in 0..depth {
            sequence = SequenceTerm::fixture(
                element_type,
                SequenceTermNode::Concat(sequence.clone(), sequence),
            );
        }
        let term = Term::Sequence(sequence);
        let fact = Proposition::Predicate {
            name: "sequence".into(),
            arguments: vec![term.clone()],
        };
        let exports = KernelTermExport::machine_export_count();
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect(&fact);
        assert_eq!(collector.carriers.program_values, BTreeSet::from([input]));
        assert!(!collector.exhausted());
        assert!(collector.carriers.nodes <= 2 * depth + 8);

        let from = int32_literal(0);
        let to = int32_literal(1);
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits_checked(&from_root, &to_replacement);
        rewrite.reserve_term_variables_once(&term);
        assert!(rewrite.reserved_variables.contains(&input));
        assert_eq!(rewrite.refusal(), None);
        assert!(!word.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn stored_numeric_proposition_fields_collect_shared_arithmetic_in_linear_work() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let input = Variable(982815);
        let mut bytes = KernelTerm::variable(KernelType::Program(ProgramType::Int32), input);
        for _ in 0..depth {
            bytes = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [bytes.clone(), bytes],
            );
        }
        let float =
            KernelTerm::float_convert(KernelFloatType::Float64, ProgramType::Int32, bytes.clone())
                .unwrap();
        let stored = StoredProgramValue::from(ExecutionValue::Shared(float.clone()));
        let term = Term::ProgramValue(stored.clone());
        let exports = (
            KernelTermExport::machine_export_count(),
            KernelTermExport::float_export_count(),
        );
        for fact in [
            Proposition::Predicate {
                name: "numeric".into(),
                arguments: vec![
                    term.clone(),
                    Term::ProgramValue(ExecutionValue::Shared(bytes.clone()).into()),
                ],
            },
            Proposition::VolatileAccess(std::sync::Arc::new(VolatileAccess {
                id: VolatileEventId(1),
                kind: VolatileAccessKind::Read,
                pointer: Address::null(),
                value_type: ProgramType::Float64,
                value: stored.clone(),
            })),
            Proposition::SequenceMembership {
                element: stored,
                sequence: SequenceTerm::fixture(
                    Some(ProgramType::Float64),
                    SequenceTermNode::Literal(SequenceValues::from_values([])),
                ),
            },
            Proposition::MemoryLoadable {
                point: Default::default(),
                memory: SymbolicMemory::new(),
                base: Address::null(),
                bytes: StoredMachineTerm::from_value(ExecutionValue::Shared(bytes.clone()))
                    .unwrap(),
                wide: false,
            },
        ] {
            let mut collector = IntegerSubstitutionVariableCollector::checked();
            collector.collect(&fact);
            assert_eq!(collector.carriers.program_values, BTreeSet::from([input]));
            assert!(!collector.exhausted());
            assert!(collector.carriers.nodes <= 2 * depth + 12);
        }
        let from = int32_literal(0);
        let to = int32_literal(1);
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits_checked(&from_root, &to_replacement);
        rewrite.reserve_term_variables_once(&term);
        assert!(rewrite.reserved_variables.contains(&input));
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count()
            ),
            exports
        );
        assert!(!float.has_cached_native_argument());
        assert!(!bytes.has_cached_native_argument());
    }
}

#[test]
fn algebraic_equalities_visit_shared_constructor_fields_once_for_variable_queries() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let ty = algebraic_match_tests::tree_type();
        let variable = Variable(982825);
        let mut tree = KernelTerm::variable(KernelType::Algebraic(ty.clone()), variable);
        for _ in 0..depth {
            tree = KernelConstructor::fixture(ty.clone(), "Pair".into(), vec![tree.clone(), tree])
                .into_term();
        }
        let equality = KernelTerm::algebraic_equal_raw([tree.clone(), tree]);
        let exports = KernelTermExport::algebraic_export_count();
        let condition = StoredConditionTerm::from_root(equality.clone()).unwrap();
        let mut vars = CarrierVariables::for_rewrite(true);
        collect_stored_condition_carriers(&condition, &mut vars);
        assert!(!vars.exhausted());
        assert_eq!(vars.algebraic, BTreeSet::from([variable]));
        assert_eq!(vars.nodes, depth + 2);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(!equality.has_cached_native_argument());
    }
}

#[test]
fn root_formed_algebraic_call_arguments_visit_shared_fields_once_without_export() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let ty = algebraic_match_tests::tree_type();
        let variable = Variable(982826);
        let mut tree = KernelTerm::variable(KernelType::Algebraic(ty.clone()), variable);
        for _ in 0..depth {
            tree = KernelConstructor::fixture(ty.clone(), "Pair".into(), vec![tree.clone(), tree])
                .into_term();
        }
        let argument =
            PureFunctionArgument::Algebraic(crate::kernel::AlgebraicArgument::from_root(tree));
        let exports = KernelTermExport::algebraic_export_count();
        let conversions = crate::omt_census::conversion_count();
        let mut vars = CarrierVariables::for_rewrite(true);
        collect_argument_carriers(&argument, &mut vars, &mut BTreeSet::new());
        assert!(!vars.exhausted());
        assert_eq!(vars.algebraic, BTreeSet::from([variable]));
        // The argument, then each shared node once.
        assert_eq!(vars.nodes, depth + 2);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert_eq!(crate::omt_census::conversion_count(), conversions);
    }
}

#[test]
fn boolean_calls_collect_shared_arithmetic_without_building_a_native_call() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(982824);
        let mut sum = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
        for _ in 0..depth {
            sum =
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [sum.clone(), sum]);
        }
        let call = KernelTerm::fixture_call(KernelType::Bool, "has_sum".into(), vec![sum]);
        let nested = KernelTerm::boolean_equal_raw([call.clone(), call.clone()]);
        let exports = KernelTermExport::machine_export_count();
        for condition in [call.clone(), nested] {
            let mut vars = CarrierVariables::for_rewrite(true);
            collect_stored_condition_carriers(
                &StoredConditionTerm::from_root(condition).unwrap(),
                &mut vars,
            );
            assert_eq!(vars.program_values, BTreeSet::from([variable]));
            assert!(!vars.exhausted());
            assert!(
                vars.nodes <= 4 * depth + 32,
                "depth {depth}, visits {}",
                vars.nodes
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!call.has_cached_native_argument());
        assert!(!call.has_cached_machine_leaf());
    }
}

#[test]
fn mixed_integer_comparisons_collect_shared_arithmetic_and_the_exact_read() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let integer = Variable(982822);
        let base = Variable(982823);
        let mut sum = KernelTerm::variable(KernelType::Integer, integer);
        for _ in 0..depth {
            sum = KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![sum.clone(), sum])
                .unwrap();
        }
        let address = Address::symbolic(base);
        let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
        let format = MachineIntegerType::UInt32;
        let read = KernelTerm::shared_scalar_read_descriptor(
            format,
            &point,
            address.shared(),
            LoadKind::UInt32,
        );
        let observed = SharedIntegerTerm::from(IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(format, read).unwrap(),
        ));
        let condition = KernelTerm::integer_comparison(
            IntegerComparisonOperator::LessThan,
            [observed.root().clone(), sum.clone()],
        )
        .unwrap();
        let fact = Proposition::condition_is(
            StoredConditionTerm::from_root(condition.clone()).unwrap(),
            true,
        );
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect_read_terms();
        collector.collect(&fact);
        assert!(!collector.exhausted());
        assert_eq!(collector.carriers.integer, BTreeSet::from([integer]));
        assert_eq!(collector.carriers.program_values, BTreeSet::from([base]));
        assert_eq!(
            collector.take_read_inputs().collect::<Vec<_>>(),
            [(
                crate::kernel::KernelMemoryRead::at(point, &address),
                LoadKind::UInt32
            )]
        );
        assert!(collector.carriers.nodes <= depth + 24);
        for root in [&sum, observed.root(), &condition] {
            assert!(!root.has_cached_native_argument());
        }
    }
}

#[test]
fn complete_pointer_equality_collects_shared_slice_count_in_linear_work() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let address = Variable(982820);
        let slice = Variable(982821);
        let count = slice.element_count();
        let mut sum = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), count);
        for _ in 0..depth {
            sum = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                [sum.clone(), sum],
            );
        }
        let thin = Pointer::new(Address::symbolic(address), ProgramType::Int32.ptr());
        let wide = thin.shared().with_element_count(sum);
        let condition = KernelTerm::pointer_equal_raw([wide.clone(), wide]);
        let fact = Proposition::condition_is(
            StoredConditionTerm::from_root(condition.clone()).unwrap(),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect(&fact);
        assert_eq!(
            collector.carriers.program_values,
            BTreeSet::from([address, slice, count])
        );
        assert!(!collector.exhausted());
        assert!(collector.carriers.nodes <= 2 * depth + 24);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!condition.has_cached_native_argument());
    }
}

#[test]
fn numeric_predicates_visit_shared_machine_arithmetic_once() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let slice = Variable(982813);
        let count = slice.element_count();
        let format = MachineIntegerType::Int32;
        let mut sum = KernelTerm::variable(KernelType::Program(format.program_type()), count);
        for _ in 0..depth {
            sum =
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [sum.clone(), sum]);
        }
        let float = KernelFloatType::Float64;
        let converted =
            KernelTerm::float_convert(float, format.program_type(), sum.clone()).unwrap();
        let condition =
            KernelTerm::float_classify(float, FloatClassification::Finite, converted).unwrap();
        let exports = KernelTermExport::machine_export_count();
        for condition in [
            condition,
            KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessThan,
                [sum.clone(), sum.clone()],
            ),
            KernelTerm::boolean_overflow_raw(
                format,
                crate::kernel::OverflowOperation::Add,
                [sum.clone(), sum],
            ),
        ] {
            let fact = Proposition::condition_is(
                StoredConditionTerm::from_root(condition.clone()).unwrap(),
                true,
            );
            let mut collector = IntegerSubstitutionVariableCollector::checked();
            collector.collect(&fact);
            assert_eq!(
                collector.carriers.program_values,
                BTreeSet::from([count, slice])
            );
            assert!(!collector.exhausted());
            assert!(
                collector.carriers.nodes <= depth + 8,
                "depth {depth}, visits {}",
                collector.carriers.nodes
            );
            assert!(!condition.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn nested_float_call_carriers_keep_shared_arguments_in_linear_work() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let format = KernelFloatType::Float64;
        let word = Variable(982811);
        let integer = Variable(982812);
        let machine = shared_machine(MachineIntegerType::Int32, int32_var(word));
        let argument = PureFunctionArgument::from(machine.clone());
        let mut root = KernelTerm::float_call(
            format,
            "mixed".into(),
            vec![
                (
                    KernelTermImport::default().argument(&argument),
                    Some(machine),
                ),
                (KernelTerm::variable(KernelType::Integer, integer), None),
            ],
        );
        for _ in 0..depth {
            root = KernelTerm::float_call(
                format,
                "twice".into(),
                vec![(root.clone(), None), (root, None)],
            );
        }
        let predicate =
            KernelTerm::float_classify(format, FloatClassification::Finite, root.clone()).unwrap();
        let exports = KernelTermExport::float_export_count();
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect(&Proposition::condition_is(
            StoredConditionTerm::from_root(predicate).unwrap(),
            true,
        ));
        assert_eq!(collector.carriers.program_values, BTreeSet::from([word]));
        assert_eq!(collector.carriers.integer, BTreeSet::from([integer]));
        assert!(!collector.exhausted());
        assert!(
            collector.carriers.nodes <= 3 * depth + 24,
            "depth {depth}, visits {}",
            collector.carriers.nodes
        );

        let from = int32_var(word);
        let to = int32_literal(7);
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let machine_outputs = crate::kernel::KernelTermExport::machine_export_count();
        let conversions = crate::omt_census::conversion_count();
        let (mut rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.float_root(FloatOperandView::Shared(&root))
        });
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert!(work <= 30 * depth + 160, "depth {depth}, work {work}");
        for _ in 0..depth {
            let KernelTermNode::FloatCall(call) = rewritten.node() else {
                panic!("nested float call")
            };
            assert_eq!(call.name, "twice");
            assert_eq!(call.arguments[0], call.arguments[1]);
            rewritten = call.arguments[0].clone();
        }
        let KernelTermNode::FloatCall(call) = rewritten.node() else {
            panic!("mixed call")
        };
        assert_eq!(call.arguments[0], to);
        assert_eq!(
            call.shared_machine_arguments[0]
                .as_ref()
                .unwrap()
                .shared_operand(),
            Some(&to)
        );
        assert_eq!(
            call.arguments[1],
            KernelTerm::variable(KernelType::Integer, integer)
        );
        assert!(call.shared_machine_arguments[1].is_none());
        assert_eq!(crate::omt_census::conversion_count(), conversions);
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            machine_outputs
        );
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }
}

#[test]
fn float_rewrite_visits_shared_conditional_arms_once() {
    let mut samples = Vec::new();
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let ty = KernelType::Program(format.program_type());
        let guard = StoredConditionTerm::variable(Variable(982850)).kernel_operand();
        let input = Variable(982851);
        let replacement = KernelTerm::variable(ty.clone(), Variable(982852));
        let build = |mut value: KernelTerm| {
            for _ in 0..depth {
                let other = KernelTerm::float_negate(format, value.clone()).unwrap();
                value = KernelTerm::written_conditional([guard.clone(), value, other])
                    .expect("type-preserving conditional");
            }
            value
        };
        let root = build(KernelTerm::variable(ty.clone(), input));
        let expected = build(replacement.clone());
        let program = BTreeMap::from([(input, TypedProgramValueReplacement::Root(replacement))]);
        let (integer, algebraic) = (BTreeMap::new(), BTreeMap::new());
        let mut rewrite = TermRewrite::for_typed_variables(&program, &integer, &algebraic);
        let exports = KernelTermExport::float_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.float_root(FloatOperandView::Shared(&root))
        });
        assert_eq!(result, expected);
        assert_eq!(rewrite.refusal(), None);
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::float_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 4 * pair[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn float_predicates_and_machine_casts_share_arithmetic_carrier_work() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let variable = Variable(982810);
        let mut sum = KernelTerm::variable(KernelType::Program(ProgramType::Float32), variable);
        for _ in 0..depth {
            sum = KernelTerm::float_binary(format, FloatBinaryOperator::Add, [sum.clone(), sum])
                .unwrap();
        }
        let wide =
            KernelTerm::float_convert(KernelFloatType::Float64, ProgramType::Float32, sum.clone())
                .unwrap();
        let cast =
            KernelTerm::numeric_float_convert(ProgramType::Int32, ProgramType::Float64, wide)
                .unwrap();
        let exports = KernelTermExport::float_export_count();
        let mut vars = CarrierVariables::for_rewrite(true);
        collect_machine_operand_carriers(&cast, &mut vars);
        assert_eq!(vars.program_values, BTreeSet::from([variable]));
        assert!(!vars.exhausted());
        assert!(
            vars.nodes <= depth + 24,
            "depth {depth}, visits {}",
            vars.nodes
        );
        for predicate in [
            KernelTerm::float_compare(
                format,
                ComparisonOperator::Equal,
                [sum.clone(), sum.clone()],
            )
            .unwrap(),
            KernelTerm::float_classify(format, FloatClassification::Finite, sum).unwrap(),
        ] {
            let condition = StoredConditionTerm::from_root(predicate.clone()).unwrap();
            let mut vars = CarrierVariables::for_rewrite(true);
            collect_stored_condition_carriers(&condition, &mut vars);
            assert_eq!(vars.program_values, BTreeSet::from([variable]));
            assert!(!vars.exhausted());
            assert_eq!(vars.nodes, depth + 2);
            assert!(!predicate.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }
}

#[test]
fn machine_conversions_collect_shared_integers_and_numeric_addresses() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let integer = Variable(982808);
        let base = Variable(982809);
        let mut sum = KernelTerm::variable(KernelType::Integer, integer);
        for _ in 0..depth {
            sum = KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![sum.clone(), sum])
                .unwrap();
        }
        let format = MachineIntegerType::UInt64;
        let cast = KernelTerm::integer_to_machine(format, sum).unwrap();
        let address = Address::symbolic(base);
        let numeric = KernelTerm::shared_pointer_address_observation(
            format,
            address.shared().clone(),
            AddressObjectClass::NONE,
        );
        let machine = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [cast.clone(), numeric.clone()],
        );
        let mut variables = CarrierVariables::for_rewrite(true);
        collect_machine_operand_carriers(&machine, &mut variables);
        assert_eq!(variables.integer, BTreeSet::from([integer]));
        assert_eq!(variables.program_values, BTreeSet::from([base]));
        assert!(!variables.exhausted());
        assert!(
            variables.nodes <= depth + 32,
            "depth {depth}, visits {}",
            variables.nodes
        );
        let mut occurrences = CarrierVariables {
            pointer_terms: Some(Vec::new()),
            ..Default::default()
        };
        collect_machine_operand_carriers(&machine, &mut occurrences);
        assert_eq!(occurrences.pointer_terms.unwrap(), [address]);
        assert!(!cast.has_cached_machine_leaf());
        assert!(!numeric.has_cached_machine_leaf());
    }
}

#[test]
fn machine_conditional_carriers_visit_each_shared_guard_node_once() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let integer = Variable(982803);
        let mut guard = KernelTerm::integer_comparison(
            IntegerComparisonOperator::LessThan,
            [
                KernelTerm::variable(KernelType::Integer, integer),
                KernelTerm::integer_literal(0.into()),
            ],
        )
        .unwrap();
        for _ in 0..depth {
            guard = KernelTerm::boolean_equal_raw([guard.clone(), guard]);
        }
        let format = MachineIntegerType::Int32;
        let word =
            |n| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(n));
        let machine =
            KernelTerm::machine_if_shared(format, [guard.clone(), word(982804), word(982805)]);
        let mut variables = CarrierVariables::for_rewrite(true);
        collect_machine_operand_carriers(&machine, &mut variables);
        assert_eq!(variables.integer, BTreeSet::from([integer]));
        assert_eq!(
            variables.program_values,
            BTreeSet::from([Variable(982804), Variable(982805)])
        );
        assert!(!variables.exhausted());
        assert!(
            variables.nodes <= depth + 40,
            "depth {depth}, visits {}",
            variables.nodes
        );
        assert!(!guard.has_cached_native_argument());
    }
}

#[test]
fn stored_address_comparisons_collect_shared_offset_carriers_in_linear_work() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let displacement = Variable(982806);
        let mut offset = KernelAddressOffset::Variable(displacement)
            .into_shared()
            .unwrap();
        for _ in 0..depth {
            offset = KernelAddressOffset::Add([offset.clone(), offset])
                .into_shared()
                .unwrap();
        }
        let base = Variable(982807);
        let address = SharedAddress::new(Address::symbolic(base).shared().block(), offset.clone());
        let null = Address::null();
        for (root, expected) in [
            (
                KernelTerm::address_equal_raw([address, null.shared().clone()]),
                BTreeSet::from([displacement, base]),
            ),
            (
                KernelTerm::address_offset_equal_raw([offset, null.shared().offset().clone()]),
                BTreeSet::from([displacement]),
            ),
        ] {
            let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
            let mut variables = CarrierVariables::for_rewrite(true);
            collect_stored_condition_carriers(&condition, &mut variables);
            assert_eq!(variables.program_values, expected);
            assert!(!variables.exhausted());
            assert!(
                variables.nodes <= depth + 6,
                "depth {depth}, visits {}",
                variables.nodes
            );
            assert!(!root.has_cached_native_argument());
        }
    }
}

#[test]
fn shared_boolean_carrier_collection_visits_each_connective_once() {
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let mut root = KernelTerm::variable(KernelType::Bool, Variable(982802));
        for _ in 0..depth {
            root = KernelTerm::boolean_equal_raw([root.clone(), root]);
        }
        let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
        let mut variables = CarrierVariables::for_rewrite(true);
        collect_stored_condition_carriers(&condition, &mut variables);
        assert_eq!(variables.nodes, depth + 1);
        assert!(!variables.exhausted());
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn shared_carrier_collection_reuses_growing_prefixes_without_exporting() {
    let mut samples = Vec::new();
    for size in [8usize, 32, 96] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(982801);
        let mut root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let machine = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                let proposition = Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::Equal.written(
                        IntegerTerm::Machine(machine.clone()).into(),
                        IntegerTerm::constant_i64(0).into(),
                    ),
                    true,
                );
                let mut collector = IntegerSubstitutionVariableCollector::checked();
                collector.collect(&proposition);
                assert!(!collector.exhausted());
                let mut found = BTreeSet::new();
                collector.extend_into(&mut found);
                assert_eq!(found, BTreeSet::from([variable]));
                assert!(!machine.has_boxed_operand());
                // Comparison forms must use the same collector without exporting.
                assert!(crate::kernel::eval::comparison_form(&proposition).is_none());
                assert!(!machine.has_boxed_operand());
            }
        });
        samples.push((size, work));
    }
    for [(small, sw), (large, lw)] in samples.array_windows() {
        assert!(lw * small * 4 <= sw * large * 5, "{samples:?}");
    }
}

#[test]
fn shared_machine_fold_endpoints_rewrite_in_linear_dag_work() {
    let mut work = Vec::new();
    for size in [16usize, 64, 256] {
        let _session = VerificationSession::enter();
        let source = int32_var(Variable(989911));
        let replacement = int32_var(Variable(989912));
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(989911));
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let endpoint = crate::kernel::SharedIntegerRangeEndpoint::from_shared(int32_literal(0))
            .unwrap()
            .with_shared_operand(root)
            .unwrap();
        let fold = Term::Integer(
            IntegerTerm::range_fold(
                IntegerRangeFoldIndex::Int32 {
                    start: endpoint.clone(),
                    end: endpoint,
                },
                IntegerTerm::constant_i64(0),
                Variable(989913),
                Variable(989914),
                IntegerTerm::var(Variable(989913)),
            )
            .into(),
        );
        let exports = KernelTermExport::machine_export_count();
        let (output, measured) = crate::instrumentation::measure_deterministic_work(|| {
            let source_root = (source).clone();
            let replacement_root = (replacement).clone();
            let mut rewrite = TermRewrite::for_bits_checked(&source_root, &replacement_root);
            let output = rewrite.term(&fold);
            assert!(rewrite.refusal().is_none());
            let (Term::Integer(original), Term::Integer(rewritten)) = (&fold, &output) else {
                panic!("Integer folds");
            };
            let mut graph = crate::kernel::equality_graph::EqualityGraph::default();
            assert!(!graph.are_integer_equal(original.old_form(), rewritten.old_form()));
            graph.add_int32_equality(&source, &replacement);
            assert!(graph.are_integer_equal(original.old_form(), rewritten.old_form()));
            output
        });
        assert!(matches!(&(
            output), term_source_0 @ Term::Integer(_) if matches!((term_source_0.integer_native(),), (Some(IntegerTerm::RangeFold { .. }),))));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "shared endpoint work: {work:?}");
    }
}

#[test]
fn retained_rewrite_sources_do_not_expand_growing_dags() {
    let mut work = Vec::new();
    for size in [16usize, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut source =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(992550));
        let replacement = int32_var(Variable(992551));
        let expected = integer_observation(format, replacement.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                source = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [source.clone(), source.clone()],
                );
                let goal = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(format, source.clone()).unwrap(),
                );
                let replacement_root = (replacement).clone();
                let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement_root);
                assert_eq!(rewrite.integer(&goal), expected);
                assert!(rewrite.changed);
                assert!(rewrite.refusal().is_none());
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "retained source work: {work:?}");
    }
}

#[test]
fn retained_rewrite_replacements_do_not_reindex_growing_prefixes() {
    let mut work = Vec::new();
    for size in [16usize, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let source =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(992560));
        let goal = IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(format, source.clone()).unwrap(),
        );
        let mut replacement =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(992561));
        let exports = KernelTermExport::machine_export_count();
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                replacement = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [
                        replacement.clone(),
                        KernelTerm::variable(
                            KernelType::Program(ProgramType::Int32),
                            Variable(992562 + index as u64),
                        ),
                    ],
                );
                let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
                let result = rewrite.integer(&goal);
                assert!(rewrite.changed);
                assert!(rewrite.refusal().is_none());
                let IntegerTerm::Machine(result) = result else {
                    panic!("machine result")
                };
                assert!(
                    matches!(result.operand_view(), MachineOperandView::Shared(root) if root == &replacement)
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 5,
            "retained replacement work: {work:?}"
        );
    }
}

#[test]
fn resource_read_collection_scales_with_selected_arguments() {
    let mut work = Vec::new();
    for size in [8usize, 16, 32, 64] {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let arguments = (0..size)
            .map(|index| {
                AlgebraicValue::Program(roots::int32_value(roots::read_root(
                    MachineIntegerType::Int32,
                    ProgramPoint::at(&memory),
                    Box::new(Address::symbolic(Variable(3_219_100 + index as u64))),
                    LoadKind::Int32,
                )))
            })
            .collect();
        let goal = Proposition::ResourceContains {
            parent: Box::new(Resource::Composite {
                name: "selected".into(),
                arguments,
            }),
            child: Box::new(Resource::Emp),
        };
        let (reads, cost) = crate::instrumentation::measure_deterministic_work(|| {
            let mut collector = IntegerSubstitutionVariableCollector::checked();
            collector.collect_read_terms();
            collector.collect(&goal);
            assert!(!collector.exhausted());
            collector.take_read_inputs().count()
        });
        assert_eq!(reads, size);
        work.push(cost);
    }
    assert!(work[0] > 0);
    for pair in work.windows(2) {
        assert!(pair[1] > pair[0]);
        assert!(
            pair[1] <= 3 * pair[0],
            "selected resource collection: {work:?}"
        );
    }
}

#[test]
fn one_proposition_read_comparison_batch_scales_with_selected_reads() {
    let mut work = Vec::new();
    for size in [8usize, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let reads: Vec<_> = (0..size)
            .map(|index| {
                roots::read_root(
                    MachineIntegerType::Int32,
                    ProgramPoint::at(&memory),
                    Box::new(Address::symbolic(Variable(4_021_000 + index as u64))),
                    LoadKind::Int32,
                )
            })
            .collect();
        let arguments = reads
            .iter()
            .map(|read| {
                let shared = read.clone();
                AlgebraicValue::Integer(IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, shared)
                        .unwrap(),
                ))
            })
            .collect();
        // All reads occur in one goal. Rewalking this goal for each replacement
        // is quadratic even though a collection of single-read goals is linear.
        let goal = Proposition::ResourceContains {
            parent: Box::new(Resource::Composite {
                name: "many_reads".into(),
                arguments,
            }),
            child: Box::new(Resource::Emp),
        };
        let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::comparison_read_batch(
                &goal,
                reads.iter().enumerate().map(|(index, read)| {
                    let (read, kind) = crate::kernel::MachineOperandView::Shared(read)
                        .written_cell()
                        .expect("written read");
                    (
                        crate::kernel::proof::term_rewrite::ComparisonReadSource::Read(read, kind),
                        crate::kernel::test_terms::stored(
                            crate::kernel::test_terms::int32_literal(index as u32),
                        ),
                    )
                }),
            )
            .expect("selected comparison")
        });
        let expected = Proposition::ResourceContains {
            parent: Box::new(Resource::Composite {
                name: "many_reads".into(),
                arguments: (0..size)
                    .map(|index| AlgebraicValue::Integer(IntegerTerm::constant_i64(index as i64)))
                    .collect(),
            }),
            child: Box::new(Resource::Emp),
        };
        assert_eq!(result, expected);
        work.push(cost);
    }
    assert!(work[0] > 0);
    for pair in work.windows(2) {
        assert!(pair[1] > pair[0]);
        assert!(pair[1] <= 3 * pair[0], "single proposition batch: {work:?}");
    }
}

#[test]
fn pointer_index_reconstruction_keeps_cold_dags_shared() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let source = int32_var(Variable(1007320));
        let target = int32_var(Variable(1007321));
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1007320));
        for _ in 0..depth {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let offset = AddressOffset::int32_scaled(
            SharedMachineIntegerTerm::from_shared(ty, root).unwrap(),
            4,
        );
        let before = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let source_root = (source).clone();
            let target_replacement = (target).clone();
            TermRewrite::for_bits_checked(&source_root, &target_replacement).offset(&offset.clone())
        });
        assert_ne!(result, offset);
        assert_eq!(KernelTermExport::machine_export_count(), before);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn compound_exact_replacement_ignores_only_call_argument_carrier() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let argument = int32_var(Variable(998_930));
    let call = |argument| {
        let application =
            SharedPureApplication::intern_fixture("compound_exact_call".into(), vec![argument]);
        KernelTermImport::default().machine_call(format, &application)
    };
    let boxed_call = call(PureFunctionArgument::from(int32_value(argument.clone())));
    let shared_call = call(PureFunctionArgument::from(
        SharedMachineIntegerTerm::from_shared(format, argument).unwrap(),
    ));
    let compound = |operation, value| {
        KernelTerm::machine_binary_shared(format, operation, [value, int32_literal(1)])
    };
    let replacement = int32_literal(13);
    let rewrite = |source: &KernelTerm, target: &KernelTerm| {
        TermRewrite::for_bits(source, &replacement)
            .shared_machine_operand(target)
            .expect("typed exact replacement")
    };
    let exports = KernelTermExport::machine_export_count();
    for depth in [4, 16, 64] {
        let mut source = boxed_call.clone();
        let mut target = shared_call.clone();
        for _ in 0..depth {
            source = compound(MachineBinaryOp::Add, source);
            target = compound(MachineBinaryOp::Add, target);
        }
        let (actual, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite(&source, &target));
        assert_eq!(actual, replacement);
        assert!(work < depth * 50 + 200, "depth={depth}: {work}");
    }
    let complement = |word| {
        KernelTerm::machine_unary_shared(format, crate::kernel::MachineUnaryOp::BitwiseNot, word)
    };
    assert_eq!(
        rewrite(
            &complement(boxed_call.clone()),
            &complement(shared_call.clone())
        ),
        replacement
    );
    let source = compound(MachineBinaryOp::Add, boxed_call);
    let distinct = compound(MachineBinaryOp::Subtract, shared_call);
    assert_eq!(rewrite(&source, &distinct), distinct);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn narrowing_rewrite_visits_scale_with_selected_expression() {
    let from = roots::uint64_var(Variable(91));
    let to = roots::uint64_var(Variable(92));
    let make = |value: &KernelTerm, size| {
        let cast = roots::legacy_cast(MachineCastSpelling::UInt32From64, value.clone());
        Term::Bitvector32(roots::stored(roots::click_call(
            "many",
            vec![PureFunctionArgument::from(roots::uint32_value(cast)); size],
            crate::kernel::DeclaredResultType::int32(),
        )))
    };
    let declared = KernelTerm::variable(
        crate::kernel::KernelType::Program(ProgramType::UInt64),
        Variable(91),
    );
    let from_root = crate::kernel::test_terms::int32_variable(91);
    for source in [&from_root, &declared] {
        for size in [16, 64, 256] {
            let to_replacement = crate::kernel::test_terms::int32_variable(92);
            let mut rewrite = TermRewrite::for_bits(source, &to_replacement);
            assert_eq!(rewrite.term(&make(&from, size)), make(&to, size));
            assert!(rewrite.changed);
            assert!(
                (size..=2 + 2 * size).contains(&rewrite.visits),
                "size {size}: {} visits",
                rewrite.visits
            );
        }
    }
}

#[test]
fn captured_call_replay_prepares_distinct_producers_and_preserves_slot_order() {
    let _session = VerificationSession::enter();
    let guard = StoredConditionTerm::variable(Variable(997_841));
    let decisions = HashMap::from([(guard.clone(), true)]);
    let format = MachineIntegerType::Int32;
    let children = [7, 11].map(|chosen| {
        PureFunctionArgument::from(shared_machine(
            format,
            machine_if(&guard, int32_literal(chosen), int32_literal(0)),
        ))
    });
    let exports = KernelTermExport::machine_export_count();
    for size in [16, 64, 256] {
        let input = roots::click_call(
            "distinct_replay",
            children.iter().cloned().cycle().take(size).collect(),
            crate::kernel::DeclaredResultType::int32(),
        );
        let before = input
            .captured_machine_application()
            .expect("captured input");
        let native = HashMap::new();
        let mut rewrite = TermRewrite::for_decided_guards(&native, &decisions);
        let result = rewrite
            .shared_machine_operand(&input)
            .expect("rewritten application");
        // Deciding a guard can select a different arm without a source substitution.
        assert_ne!(result, input);
        let application = result
            .captured_machine_application()
            .expect("captured result");
        assert_ne!(application.payload_id(), before.payload_id());
        assert_eq!(application.name(), before.name());
        assert_eq!(application.arity(), size);
        for i in 0..size {
            assert_eq!(before.argument(i), &children[i % 2]);
            let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word)) =
                application.argument(i)
            else {
                panic!("expected a shared producer at {i}");
            };
            assert_eq!(word.ty(), format);
            assert_eq!(word.producer(), &int32_literal([7, 11][i % 2]));
        }
        assert!(!before.has_native_call_output());
        assert!(!application.has_native_call_output());
        assert!(
            (size..=2 + 2 * size).contains(&rewrite.visits),
            "size {size}: {} visits",
            rewrite.visits
        );
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn conditional_reduction_work_scales_with_selected_expression() {
    let condition = crate::kernel::StoredConditionTerm::variable(Variable(51));
    let conditions = HashMap::from([(condition.clone(), true)]);
    for size in [16, 64, 256] {
        let input = Term::Bitvector32(roots::stored(roots::click_call(
            "many",
            vec![
                PureFunctionArgument::from(int32_value(machine_if(
                    &condition.clone(),
                    int32_literal(7),
                    int32_literal(0)
                ),));
                size
            ],
            crate::kernel::DeclaredResultType::int32(),
        )));
        let expected = Term::Bitvector32(roots::stored(roots::click_call(
            "many",
            vec![
                PureFunctionArgument::from(crate::kernel::test_terms::int32_literal_value(7));
                size
            ],
            crate::kernel::DeclaredResultType::int32(),
        )));
        let native = HashMap::new();
        let mut rewrite = TermRewrite::for_decided_guards(&native, &conditions);
        assert_eq!(rewrite.term(&input), expected);
        // An exact guard lookup selects the arm before the guard needs rewriting.
        assert!(
            (size..=2 + 2 * size).contains(&rewrite.visits),
            "size {size}: {} visits",
            rewrite.visits
        );
    }
}

#[test]
fn pointer_comparison_offset_canonicalization_keeps_count_output_cold() {
    let work = [4, 16, 64].map(|arity| {
        let _session = crate::kernel::VerificationSession::enter();
        let application = SharedPureApplication::intern(
            "count_for_offset_canonicalization".into(),
            vec![PureFunctionArgument::from(ProgramValue::Void); arity],
        );
        let wide = Pointer::new(
            Address::symbolic(Variable(1_006_499)),
            ProgramType::UInt8.ptr(),
        )
        .with_application_count(&application);
        let from = int32_var(Variable(1_006_500));
        let to = int32_literal(8);
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits(&from_root, &to_replacement);
        let exports = KernelTermExport::machine_export_count();
        let (pointers, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.rewrite_pointer_operands(wide.clone(), wide)
        });
        for pointer in pointers {
            assert_eq!(
                pointer.counted_application().unwrap().payload_id(),
                application.payload_id(),
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work
    });
    assert!(work.windows(2).all(|pair| pair[1] <= 5 * pair[0]));
}

#[test]
fn pointer_count_rewrite_reads_retained_application_slots_directly() {
    let work = [4, 16, 64].map(|arity| {
        let _session = crate::kernel::VerificationSession::enter();
        let from = int32_var(Variable(1_006_501));
        let to = int32_literal(8);
        let mut args = vec![PureFunctionArgument::from(int32_value(from.clone()))];
        args.extend(std::iter::repeat_n(
            PureFunctionArgument::from(ProgramValue::Void),
            arity - 1,
        ));
        let application = SharedPureApplication::intern("rewrite_written_count".into(), args);
        let count = KernelTerm::application_count(&application);
        let pointer = Pointer::new(
            Address::symbolic(Variable(1_006_502)),
            ProgramType::UInt8.ptr(),
        )
        .with_application_count(&application)
        .with_replaced_element_count(count.clone());
        let from_root = (from).clone();
        let to_replacement = (to).clone();
        let mut rewrite = TermRewrite::for_bits(&from_root, &to_replacement);
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.value(&ProgramValue::Pointer(pointer))
        });
        let ProgramValue::Pointer(pointer) = value else {
            panic!("rewritten wide pointer");
        };
        let application = pointer.counted_application().expect("retained count");
        assert_eq!(
            application.argument(0),
            &PureFunctionArgument::from(int32_value(to.clone()))
        );
        assert_eq!(application.arity(), arity);
        assert!(rewrite.refusal().is_none());
        assert!(!count.has_cached_machine_leaf());
        work
    });
    assert!(work.windows(2).all(|pair| pair[1] <= 5 * pair[0]));
}

#[test]
fn shared_variable_leaf_work_is_independent_of_unrelated_typed_replacements() {
    // The shared walker's Variable leaf looks a typed replacement up by its
    // variable: unrelated replacements never add work.
    let leaves = 32;
    let mut measured = Vec::new();
    for unrelated in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = |index: usize| Variable(970_100 + index as u64);
        let mut word = int32_var(variable(0));
        for index in 1..leaves {
            word = binary_root!(Int32, Add, word, int32_var(variable(index)));
        }
        let input = IntegerTerm::Machine(shared_machine(format, word));
        let mut program_values = BTreeMap::from([(
            variable(0),
            TypedProgramValueReplacement::Variable(Variable(970_099)),
        )]);
        for index in 0..unrelated {
            program_values.insert(
                Variable(971_000 + index as u64),
                TypedProgramValueReplacement::Root(
                    crate::kernel::proof::term_rewrite::machine_literal_root(
                        MachineIntegerType::Int32,
                        (index as u32) as u128,
                    ),
                ),
            );
        }
        let integer = BTreeMap::new();
        let algebraic = BTreeMap::new();
        let mut rewrite = TermRewrite::for_typed_variables(&program_values, &integer, &algebraic);
        let (output, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite.integer(&input));
        assert!(rewrite.changed, "the related replacement applies");
        assert_ne!(output, input);
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "leaf work grows with unrelated replacements: {measured:?}"
    );
}

#[test]
fn word_leaf_comparison_rewrite_work_is_independent_of_unrelated_typed_replacements() {
    // A comparison of a variable with a literal is admitted to the shared
    // walker by its node kinds alone: unrelated replacements never add work,
    // and the result is the comparison of the replaced word.
    let mut measured = Vec::new();
    for unrelated in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let compare = |left: &KernelTerm| {
            root_condition::written_comparison(
                format,
                CompareRelation::LessThan,
                [left, &int32_literal(7)],
            )
        };
        let input = compare(&int32_var(Variable(972_000)));
        let replacement = int32_var(Variable(972_001));
        let mut program_values = BTreeMap::from([(
            Variable(972_000),
            TypedProgramValueReplacement::Variable(Variable(972_001)),
        )]);
        for index in 0..unrelated {
            program_values.insert(
                Variable(973_000 + index as u64),
                TypedProgramValueReplacement::Root(
                    crate::kernel::proof::term_rewrite::machine_literal_root(
                        MachineIntegerType::Int32,
                        (index as u32) as u128,
                    ),
                ),
            );
        }
        let integer = BTreeMap::new();
        let algebraic = BTreeMap::new();
        let mut rewrite = TermRewrite::for_typed_variables(&program_values, &integer, &algebraic);
        let (output, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.rewrite_written_field(&input)
        });
        assert!(rewrite.changed, "the related replacement applies");
        assert_eq!(output, compare(&replacement));
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "comparison work grows with unrelated replacements: {measured:?}"
    );
}

#[test]
fn load_leaf_comparison_rewrite_work_is_independent_of_unrelated_typed_replacements() {
    // A comparison of a load with a literal is admitted to the shared walker
    // by its node kinds alone; unrelated replacements never add work and
    // leave the comparison as it is.
    let mut measured = Vec::new();
    for unrelated in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let memory = crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new());
        let pointer = Address::new(
            AddressBase::Symbolic(Variable(974_000)),
            scaled_int32_root(int32_var(Variable(974_001)), 4),
        );
        let read = read_word(
            crate::kernel::ProgramPoint::at(&memory),
            Box::new(pointer),
            LoadKind::Int32,
        );
        let input = root_condition::written_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [&read, &int32_literal(0)],
        );
        let program_values = (0..unrelated)
            .map(|index| {
                (
                    Variable(975_000 + index as u64),
                    TypedProgramValueReplacement::Root(
                        crate::kernel::proof::term_rewrite::machine_literal_root(
                            MachineIntegerType::Int32,
                            (index as u32) as u128,
                        ),
                    ),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let integer = BTreeMap::new();
        let algebraic = BTreeMap::new();
        let mut rewrite = TermRewrite::for_typed_variables(&program_values, &integer, &algebraic);
        let (output, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.rewrite_written_field(&input)
        });
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(output, input);
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "comparison work grows with unrelated replacements: {measured:?}"
    );
}

#[test]
fn cast_leaf_comparison_rewrite_work_is_independent_of_unrelated_typed_replacements() {
    // A comparison of a cast variable with a literal is admitted to the
    // shared walker by its root kinds alone: unrelated replacements never add
    // work, and every size rewrites the cast to the same comparison.
    let mut measured = Vec::new();
    let mut outputs = Vec::new();
    for unrelated in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let compare = |word: &KernelTerm| {
            let cast = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                MachineIntegerType::Int32,
                MachineIntegerType::Int64,
                word.clone(),
            );
            root_condition::written_comparison(
                MachineIntegerType::Int64,
                CompareRelation::LessThan,
                [&cast, &int64_literal(7)],
            )
        };
        let input = compare(&int32_var(Variable(976_000)));
        let mut program_values = BTreeMap::from([(
            Variable(976_000),
            TypedProgramValueReplacement::Variable(Variable(976_001)),
        )]);
        for index in 0..unrelated {
            program_values.insert(
                Variable(977_000 + index as u64),
                TypedProgramValueReplacement::Root(
                    crate::kernel::proof::term_rewrite::machine_literal_root(
                        MachineIntegerType::Int32,
                        (index as u32) as u128,
                    ),
                ),
            );
        }
        let integer = BTreeMap::new();
        let algebraic = BTreeMap::new();
        let mut rewrite = TermRewrite::for_typed_variables(&program_values, &integer, &algebraic);
        let (output, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.rewrite_written_field(&input)
        });
        assert!(rewrite.changed, "the related replacement applies");
        assert_ne!(output, input);
        outputs.push(output);
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "comparison work grows with unrelated replacements: {measured:?}"
    );
    assert!(outputs.iter().all(|output| *output == outputs[0]));
}

/// Moving `a + i0 + i1 + ..` by `a == q` walks the additions once.
#[test]
fn moving_an_offset_pointer_is_linear_in_its_additions() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Pointer::new(
        Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(998_100), 1),
        ),
        ProgramType::UInt8.ptr(),
    );
    let to = Pointer::new(
        Address::symbolic(Variable(998_101)),
        ProgramType::UInt8.ptr(),
    );
    let samples = [16u64, 32, 64, 128].map(|additions| {
        let offset = (0..additions).fold(from.address().offset.clone(), |offset, index| {
            AddressOffset::add(
                offset,
                crate::kernel::test_terms::int32_var_offset(Variable(998_200 + index), 4),
            )
        });
        let input = ProgramValue::Pointer(
            from.clone()
                .with_address(from.address().with_offset(offset)),
        );
        let (moved, work) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_pointer_value_exact(&from, &to).value(&input)
        });
        let ProgramValue::Pointer(moved) = moved else {
            panic!("a pointer rewrites to a pointer")
        };
        assert_eq!(moved.address().base, to.address().base);
        work
    });
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 5 / 2),
        "moving an offset pointer must be linear in its additions: {samples:?}"
    );
}
