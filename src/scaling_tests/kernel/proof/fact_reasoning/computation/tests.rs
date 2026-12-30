// Goal-local computational refusal must not traverse the selected states.
use super::*;

/// An algebraic goal operand as producers hold it: its typed root, built
/// before the measured check.
fn rooted(term: AlgebraicTerm) -> Term {
    let stored = StoredAlgebraicTerm::from(term);
    Term::Algebraic(
        StoredAlgebraicTerm::from_root(stored.kernel_operand()).expect("algebraic root"),
    )
}

#[test]
fn wide_integer_conversion_comparison_skips_the_dormant_arm() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int64;
    let exact =
        KernelTerm::integer_to_machine(format, KernelTerm::integer_literal((-1).into())).unwrap();
    let selected = KernelTerm::written_machine_literal(MachineIntegerType::UInt64, u64::MAX.into())
        .with_machine_observation_type(format);
    let one = KernelTerm::written_machine_literal(format, 1);
    let mut dormant = one.clone();
    let mut depth = 0;
    let mut baseline = None;
    for size in [16, 64, 256] {
        for _ in depth..size {
            dormant = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [dormant, one.clone()],
            );
        }
        depth = size;
        for truth in [false, true] {
            let [yes, no] = if truth {
                [selected.clone(), dormant.clone()]
            } else {
                [dormant.clone(), selected.clone()]
            };
            let choice = KernelTerm::machine_if_shared(
                format,
                [KernelTerm::boolean_literal(truth), yes, no],
            );
            let field = StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::Equal,
                [&choice, &exact].map(MachineOperandView::Shared),
            );
            let exports = KernelTermExport::machine_export_count();
            let (value, work) =
                crate::instrumentation::measure_deterministic_work(|| condition_value(&field));
            assert_eq!(value, Some(true));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= *baseline.get_or_insert(work) + 8, "{size}: {work}");
        }
    }
}

#[test]
fn literal_conditional_computation_skips_the_dormant_arm() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let selected = KernelTerm::int32_literal(23);
    let unequal = KernelTerm::int32_literal(24);
    let one = KernelTerm::int32_literal(1);
    let mut dormant =
        KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(991010));
    let mut depth = 0;
    let mut baseline = None;
    for size in [16, 64, 256] {
        for _ in depth..size {
            dormant = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [dormant, one.clone()],
            );
        }
        depth = size;
        for truth in [false, true] {
            let arms = if truth {
                [selected.clone(), dormant.clone()]
            } else {
                [dormant.clone(), selected.clone()]
            };
            let choice = KernelTerm::machine_if_shared(
                format,
                [
                    KernelTerm::boolean_literal(truth),
                    arms[0].clone(),
                    arms[1].clone(),
                ],
            );
            for (operands, answer) in [([&choice, &selected], true), ([&unequal, &choice], false)] {
                let predicate = StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    operands.map(MachineOperandView::Shared),
                );
                let exports = KernelTermExport::machine_export_count();
                let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
                    condition_value(&predicate)
                });
                assert_eq!(value, Some(answer));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(work <= *baseline.get_or_insert(work) + 8, "{size}: {work}");
            }
        }
    }
}

/// A cast Boolean is read from its literal guard and the arm that selects.
/// A dormant arm is not walked, and a guard that is not literal decides nothing.
#[test]
fn literal_boolean_cast_computation_skips_what_it_does_not_select() {
    let _session = VerificationSession::enter();
    let byte = |value| KernelTerm::written_machine_literal(MachineIntegerType::UInt8, value);
    let equal = |format, operands: [&KernelTerm; 2]| {
        StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            operands.map(MachineOperandView::Shared),
        )
    };
    let test = |value| equal(MachineIntegerType::UInt8, [&byte(1), &byte(value)]).kernel_operand();
    let one = KernelTerm::int32_literal(1);
    let mut chain = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(991011));
    let mut depth = 0;
    let mut baselines = [None; 2];
    for size in [16, 64, 256] {
        for _ in depth..size {
            chain = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [chain, one.clone()],
            );
        }
        depth = size;
        let symbolic = equal(MachineIntegerType::Int32, [&chain, &one]).kernel_operand();
        let literal = KernelTerm::boolean_literal;
        for (guard, truth) in [
            (
                KernelTerm::boolean_if([test(0), symbolic.clone(), literal(true)]),
                Some(true),
            ),
            (
                KernelTerm::boolean_if([test(1), literal(false), symbolic.clone()]),
                Some(false),
            ),
            (
                KernelTerm::boolean_if([symbolic.clone(), literal(false), literal(true)]),
                None,
            ),
            (symbolic, None),
        ] {
            for (index, format) in [MachineIntegerType::Int32, MachineIntegerType::Int64]
                .into_iter()
                .enumerate()
            {
                let cast = KernelTerm::boolean_cast(format, guard.clone());
                let claim = equal(format, [&cast, &KernelTerm::machine_word(format, 1)]);
                let (value, work) =
                    crate::instrumentation::measure_deterministic_work(|| condition_value(&claim));
                assert_eq!(value, truth);
                if truth.is_some() {
                    assert_eq!(work, *baselines[index].get_or_insert(work), "{size}");
                }
            }
        }
    }
}

#[test]
fn selected_constructor_payload_check_scales_with_written_fields() {
    let types = [
        AlgebraicValueType::Program(ProgramType::Int32),
        AlgebraicValueType::Program(ProgramType::UInt64),
        AlgebraicValueType::Program(ProgramType::Bool),
        AlgebraicValueType::Integer,
    ];
    let sizes = [8, 32, 128];
    for (ty, size) in types.iter().flat_map(|ty| sizes.map(|size| (ty, size))) {
        let _session = VerificationSession::enter();
        let mut scrutinee = KernelMatch::test_scrutinee(vec![ty.clone(); size]);
        let constructor = |fields| AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields,
        };
        let value = |id| {
            let variable = Variable(id);
            match ty {
                AlgebraicValueType::Integer => AlgebraicValue::Integer(IntegerTerm::var(variable)),
                AlgebraicValueType::Program(ProgramType::Bool) => {
                    AlgebraicValue::Program(ProgramValue::bool_variable(variable))
                }
                AlgebraicValueType::Program(program_type) => AlgebraicValue::Program(
                    MachineIntegerType::from_program_type(*program_type)
                        .unwrap()
                        .symbolic_value(variable),
                ),
                _ => unreachable!(),
            }
        };
        let mut fields = (0..size)
            .map(|i| value(992_300 + i as u64))
            .collect::<Vec<_>>();
        if *ty == AlgebraicValueType::Program(ProgramType::Bool) {
            fields[0] = AlgebraicValue::Program(ProgramValue::bool_constant(true));
        }
        scrutinee.node = constructor(fields.clone());
        let bindings = (0..size)
            .map(|i| value(992_100 + i as u64))
            .collect::<Vec<_>>();
        let mut expected_fields = fields.into_iter().rev().collect::<Vec<_>>();
        let mut result_fields = bindings.iter().cloned().rev().collect::<Vec<_>>();
        let extra_field = match ty {
            AlgebraicValueType::Program(ProgramType::UInt64) => {
                AlgebraicValue::Program(crate::kernel::ProgramValue::uint64_literal(7))
            }
            _ => value(992_500),
        };
        expected_fields[0] = extra_field.clone();
        result_fields[0] = extra_field;
        let expected = AlgebraicTerm {
            algebraic_type: scrutinee.algebraic_type.clone(),
            node: constructor(expected_fields),
        };
        let body = AlgebraicTerm {
            algebraic_type: scrutinee.algebraic_type.clone(),
            node: constructor(result_fields),
        };
        let matched = AlgebraicTerm {
            algebraic_type: scrutinee.algebraic_type.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings,
                    body,
                }],
            },
        };
        let goal = Proposition::Equal(rooted(matched), rooted(expected));
        let (proved, work) =
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal));
        assert!(proved);
        assert!((2 * size..=8 * size + 48).contains(&work), "{size}: {work}");
    }
}

#[test]
fn algebraic_constructor_payload_check_scales_with_written_fields() {
    let field_type = AlgebraicValueType::application("Color".into(), vec![]);
    let colors: std::sync::Arc<[AlgebraicVariantType]> = [
        AlgebraicVariantType {
            name: "Red".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Green".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Layer".into(),
            fields: vec![field_type.clone()],
        },
    ]
    .into();
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut scrutinee = KernelMatch::test_scrutinee(vec![field_type.clone(); size]);
        let outer = &mut scrutinee.algebraic_type;
        *outer = AlgebraicSchemas::new(std::collections::BTreeMap::from([
            (outer.value_type(), outer.shared_variants()),
            (field_type.clone(), colors.clone()),
        ]))
        .resolve(&outer.value_type())
        .unwrap();
        let color = outer.resolve_nested_type(&field_type).unwrap();
        let value = |node| {
            AlgebraicValue::Algebraic(AlgebraicTerm {
                algebraic_type: color.clone(),
                node,
            })
        };
        let variable = |id| value(AlgebraicTermNode::Variable(Variable(id)));
        let tag = |variant: &str| {
            value(AlgebraicTermNode::Constructor {
                variant: variant.into(),
                fields: vec![],
            })
        };
        let layer = |field| {
            value(AlgebraicTermNode::Constructor {
                variant: "Layer".into(),
                fields: vec![field],
            })
        };
        let mut fields = (0..size)
            .map(|i| variable(994_300 + i as u64))
            .collect::<Vec<_>>();
        // The scrutinee reads this ID before the arm introduces its binding.
        fields[0] = layer(variable(994_101));
        let bindings = (0..size)
            .map(|i| variable(994_100 + i as u64))
            .collect::<Vec<_>>();
        let arm = |fields| AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields,
        };
        scrutinee.node = arm(fields.clone());
        let mut expected = fields.into_iter().rev().map(layer).collect::<Vec<_>>();
        let mut result = bindings
            .iter()
            .cloned()
            .rev()
            .map(layer)
            .collect::<Vec<_>>();
        for fields in [&mut expected, &mut result] {
            fields[0] = layer(variable(994_500));
            fields[1] = layer(layer(tag("Green")));
        }
        let algebraic_type = scrutinee.algebraic_type.clone();
        let expected = AlgebraicTerm {
            algebraic_type: algebraic_type.clone(),
            node: arm(expected),
        };
        let body = AlgebraicTerm {
            algebraic_type: algebraic_type.clone(),
            node: arm(result),
        };
        let matched = AlgebraicTerm {
            algebraic_type,
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    bindings,
                    binding_names: Default::default(),
                    body,
                }],
            },
        };
        let goal = Proposition::Equal(rooted(matched), rooted(expected));
        let (proved, work) =
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal));
        assert!(proved);
        assert!((3 * size..=8 * size + 48).contains(&work), "{size}: {work}");
    }
}

#[test]
fn nested_constructor_selection_reuses_closed_payloads() {
    let field_type = AlgebraicValueType::application("Chain".into(), vec![]);
    let variants: std::sync::Arc<[AlgebraicVariantType]> = [
        AlgebraicVariantType {
            name: "End".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Link".into(),
            fields: vec![field_type.clone()],
        },
    ]
    .into();
    for depth in [4_u64, 8, 16] {
        let _session = VerificationSession::enter();
        let flag = Variable(995_900);
        let mut scrutinee = KernelMatch::test_scrutinee(vec![
            field_type.clone(),
            AlgebraicValueType::Program(ProgramType::Bool),
        ]);
        let outer = &mut scrutinee.algebraic_type;
        *outer = AlgebraicSchemas::new(std::collections::BTreeMap::from([
            (outer.value_type(), outer.shared_variants()),
            (field_type.clone(), variants.clone()),
        ]))
        .resolve(&outer.value_type())
        .unwrap();
        let chain = outer.resolve_nested_type(&field_type).unwrap();
        let constructor = |variant: &str, fields| AlgebraicTermNode::Constructor {
            variant: variant.into(),
            fields,
        };
        let value = |node| AlgebraicTerm {
            algebraic_type: chain.clone(),
            node,
        };
        let end = value(constructor("End", vec![]));
        let link = |field| value(constructor("Link", vec![AlgebraicValue::Algebraic(field)]));
        let variable = |index| AlgebraicTerm {
            algebraic_type: chain.clone(),
            node: AlgebraicTermNode::Variable(Variable(995_000 + index)),
        };
        let field = (0..depth).fold(end.clone(), |field, _| link(field));
        scrutinee.node = constructor(
            "Arm",
            vec![
                AlgebraicValue::Algebraic(field),
                AlgebraicValue::Program(ProgramValue::bool_constant(true)),
            ],
        );
        let mut body = variable(depth);
        for index in (0..depth).rev() {
            body = AlgebraicTerm {
                algebraic_type: chain.clone(),
                node: AlgebraicTermNode::Match {
                    scrutinee: Box::new(variable(index)),
                    arms: vec![
                        AlgebraicResultMatchArm {
                            variant: "End".into(),
                            binding_names: Default::default(),
                            bindings: vec![],
                            body: link(end.clone()),
                        },
                        AlgebraicResultMatchArm {
                            variant: "Link".into(),
                            binding_names: Default::default(),
                            bindings: vec![AlgebraicValue::Algebraic(variable(index + 1))],
                            body,
                        },
                    ],
                },
            };
            body = value(AlgebraicTermNode::If {
                condition: crate::kernel::StoredConditionTerm::variable(flag),
                then_term: Box::new(body),
                else_term: Box::new(link(end.clone())),
            });
        }
        let matched = AlgebraicTerm {
            algebraic_type: chain.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings: vec![
                        AlgebraicValue::Algebraic(variable(0)),
                        AlgebraicValue::Program(ProgramValue::of_stored_bool(
                            crate::kernel::StoredConditionTerm::variable(flag),
                        )),
                    ],
                    body,
                }],
            },
        };
        // Reuse a binder ID from the left match. Its right-hand value
        // comes from this match's own scrutinee.
        let expected = AlgebraicTerm {
            algebraic_type: chain.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(link(end.clone())),
                arms: vec![
                    AlgebraicResultMatchArm {
                        variant: "End".into(),
                        binding_names: Default::default(),
                        bindings: vec![],
                        body: link(end),
                    },
                    AlgebraicResultMatchArm {
                        variant: "Link".into(),
                        binding_names: Default::default(),
                        bindings: vec![AlgebraicValue::Algebraic(variable(0))],
                        body: variable(0),
                    },
                ],
            },
        };
        let goal = Proposition::Equal(rooted(matched), rooted(expected));
        let (proved, work) =
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal));
        assert!(proved);
        let depth = depth as usize;
        assert!(
            (5 * depth..=5 * depth + 32).contains(&work),
            "{depth}: {work}"
        );
    }
}

#[test]
fn nested_constructor_payload_check_scales_with_selected_arms() {
    for depth in [4, 8, 16] {
        let _session = VerificationSession::enter();
        let original = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
        let value =
            |index: u64| AlgebraicValue::Integer(IntegerTerm::var(Variable(993_000 + index)));
        let constructor = |index| AlgebraicTerm {
            algebraic_type: original.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![value(index)],
            },
        };
        let mut matched = constructor(depth);
        for index in (0..depth).rev() {
            matched = AlgebraicTerm {
                algebraic_type: original.algebraic_type.clone(),
                node: AlgebraicTermNode::Match {
                    scrutinee: Box::new(constructor(index)),
                    arms: vec![AlgebraicResultMatchArm {
                        variant: "Arm".into(),
                        binding_names: Default::default(),
                        bindings: vec![value(index + 1)],
                        body: matched,
                    }],
                },
            };
        }
        let goal = Proposition::Equal(rooted(matched), rooted(constructor(0)));
        let (proved, work) =
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal));
        assert!(proved);
        let depth = depth as usize;
        assert!(
            (2 * depth..=4 * depth + 16).contains(&work),
            "{depth}: {work}"
        );
    }
}

#[test]
fn constructor_match_computation_visits_shared_terms_once() {
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Wrap".into(),
            fields: vec![AlgebraicValueType::Integer],
        }]
        .into();
        let ty = AlgebraicType::test_definition(
            AlgebraicValueType::application("Boxed".into(), vec![]),
            variants,
        );
        let field = IntegerTerm::var(Variable(970101));
        let binder = IntegerTerm::var(Variable(970102));
        let mut left: SharedIntegerTerm = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(AlgebraicTerm {
                algebraic_type: ty,
                node: AlgebraicTermNode::Constructor {
                    variant: "Wrap".into(),
                    fields: vec![AlgebraicValue::Integer(field.clone())],
                },
            }),
            arms: vec![AlgebraicIntegerMatchArm {
                binding_names: Default::default(),
                variant: "Wrap".into(),
                bindings: vec![AlgebraicValue::Integer(binder.clone())],
                body: binder.into(),
            }],
        }
        .into();
        let mut right: SharedIntegerTerm = field.into();
        for _ in 0..depth {
            left = IntegerTerm::Add(left.clone(), left).into();
            right = IntegerTerm::Add(right.clone(), right).into();
        }
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(left, right),
            true,
        );
        let (proved, work) =
            crate::instrumentation::measure_deterministic_work(|| computes_leaf(&goal));
        assert!(proved);
        assert!(work <= 64 * depth + 1024, "{depth}: {work}");
    }
}

#[test]
fn stored_byte_order_uses_only_the_exact_cells() {
    let _session = VerificationSession::enter();
    let block = |name: &str| {
        Address::new(
            AddressBase::Concrete(name.into()),
            AddressOffset::constant(0),
        )
    };
    let left = block("byte-order-left");
    let right = block("byte-order-right");
    let other = block("byte-order-other");
    let format = MachineIntegerType::Int32;
    let read = |memory: &SymbolicMemory, pointer: Address| {
        crate::kernel::test_terms::machine_cast(
            MachineIntegerType::UInt8,
            format,
            crate::kernel::test_terms::read_word(
                ProgramPoint::at(&crate::kernel::intern_memory(memory.clone())),
                Box::new(pointer),
                LoadKind::UInt8,
            ),
        )
    };
    let before = SymbolicMemory::new()
        .with_block(left.base.clone(), 256)
        .with_block(right.base.clone(), 1)
        .with_block(other.base.clone(), 256);
    let order = |memory: &SymbolicMemory, left_address, right_address| {
        Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                format,
                CompareRelation::LessThan,
                [
                    crate::kernel::MachineOperandView::Shared(&read(memory, left_address)),
                    crate::kernel::MachineOperandView::Shared(&read(memory, right_address)),
                ],
            ),
            true,
        )
    };
    let right_only = before.store(right.clone(), uint8(255));
    let seeded_left = right_only.clone().with_seeded_cells(
        left.clone(),
        1,
        ProgramType::UInt8,
        0,
        16,
        crate::kernel::intern_memory_ref(&right_only),
    );
    for memory in [&right_only, &seeded_left] {
        let unknown = order(memory, left.clone(), right.clone());
        assert!(!computes_leaf(&unknown));
        assert!(!computes_leaf(&Proposition::Not(Box::new(unknown))));
    }

    let samples = [(4, 4), (64, 4), (256, 4), (4, 64), (4, 256)].map(|(related, unrelated)| {
        let runs = (0..related)
            .map(|offset| ConstantRun {
                offset,
                stride: 1,
                count: 1,
                value: uint8(if offset == 0 { 0 } else { 7 }),
            })
            .collect::<Vec<_>>();
        let mut memory = right_only.clone().seed_fresh_declared_runs(&left, &runs);
        for offset in 0..unrelated {
            memory = memory.store(other.offset_by_bytes(offset), uint8(7));
        }
        let overwritten = memory.clone().store(left.clone(), uint8(255));
        assert!(!computes_leaf(&order(
            &overwritten,
            left.clone(),
            right.clone()
        )));
        let increasing = order(&memory, left.clone(), right.clone());
        let decreasing = order(&memory, right.clone(), left.clone());
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(computes_leaf(&increasing));
            assert!(!computes_leaf(&decreasing));
            assert!(computes_leaf(&Proposition::Not(Box::new(decreasing))));
        });
        work
    });
    assert!(
        samples[0] > 0 && samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn cached_read_definedness_checks_only_the_selected_typed_cell() {
    let _session = VerificationSession::enter();
    let selected = Address::new(
        AddressBase::Concrete("local:definedness-read".into()),
        AddressOffset::constant(0),
    );
    let unrelated = Address::new(
        AddressBase::Concrete("local:other-definedness-read".into()),
        AddressOffset::constant(0),
    );
    let int32 = |value| crate::kernel::test_terms::int32_literal_value(value);
    let before = SymbolicMemory::new()
        .with_block(selected.base.clone(), 4096)
        .with_block(unrelated.base.clone(), 4096);
    let defined =
        |memory: &SymbolicMemory, pointer: Address, value_type| Proposition::MemoryReadDefined {
            point: Default::default(),
            at: None,
            memory: memory.clone(),
            pointer,
            value_type,
        };
    let before_store = defined(&before, selected.clone(), ProgramType::Int32);
    assert!(!computes_leaf(&before_store));
    assert!(!computes_leaf(&Proposition::Not(Box::new(before_store))));

    let work = [(4, 4), (64, 4), (256, 4), (4, 64), (4, 256)].map(|(related, other)| {
        let seeded = before.clone().with_seeded_cells(
            selected.clone(),
            4,
            ProgramType::Int32,
            0,
            related,
            crate::kernel::intern_memory_ref(&before),
        );
        let seeded_read = defined(
            &seeded,
            selected.offset_by_bytes((related - 1) * 4),
            ProgramType::Int32,
        );
        let mut memory = before.clone();
        for slot in 1..=related {
            memory = memory.store(selected.offset_by_bytes(slot * 4), int32(slot));
            memory = memory.store(selected.clone(), int32(slot));
        }
        for slot in 0..other {
            memory = memory.store(unrelated.offset_by_bytes(slot * 4), int32(slot));
        }
        let typed = defined(&memory, selected.clone(), ProgramType::Int32);
        let wrong_type = defined(&memory, selected.clone(), ProgramType::Int64);
        let (results, work) = crate::instrumentation::measure_deterministic_work(|| {
            [
                computes_leaf(&typed),
                computes_leaf(&wrong_type),
                computes_leaf(&seeded_read),
            ]
        });
        assert_eq!(results, [true, false, true]);
        let retired = memory.without_local_block(&selected.base);
        assert!(!computes_leaf(&defined(
            &retired,
            selected.clone(),
            ProgramType::Int32
        )));
        work
    });
    assert!(
        work[0] > 0 && work.iter().all(|sample| *sample == work[0]),
        "{work:?}"
    );
}

#[test]
fn declared_word_definedness_requires_its_complete_initialized_representation() {
    let _session = VerificationSession::enter();
    let pointer = Address::new(
        AddressBase::Concrete("local:initialized-word".into()),
        AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new().with_declared_scalar_block(
        pointer.base.clone(),
        4,
        ProgramType::UInt32,
    );
    let valid_at = |memory, pointer, value_type| {
        computes_leaf(&Proposition::MemoryReadDefined {
            point: Default::default(),
            at: None,
            memory,
            pointer,
            value_type,
        })
    };
    let partial = memory.clone().with_initialized_object(&pointer, 3);
    let full = memory.with_initialized_object(&pointer, 4);
    assert!(!valid_at(partial, pointer.clone(), ProgramType::UInt32));
    assert!(!valid_at(full.clone(), pointer.clone(), ProgramType::Int32));
    assert!(!valid_at(
        full.clone(),
        pointer.offset_by_bytes(1),
        ProgramType::UInt32
    ));
    assert!(valid_at(full, pointer, ProgramType::UInt32));
}

#[test]
fn computation_refusal_is_independent_of_memory_history() {
    let mut costs = Vec::new();
    for size in [4, 16, 64, 256] {
        let _session = VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Concrete("computation-read".into()),
            AddressOffset::constant(0),
        );
        let other = Address::new(
            AddressBase::Concrete("computation-write".into()),
            AddressOffset::constant(0),
        );
        let before = crate::kernel::intern_memory(
            SymbolicMemory::new()
                .with_block("computation-read", 4)
                .with_block("computation-write", 4),
        );
        let mut after = before.memory().clone();
        for _ in 0..size {
            after = after.store(
                other.clone(),
                crate::kernel::test_terms::int32_literal_value(7),
            );
        }
        let after = crate::kernel::intern_memory(after);
        let left = crate::kernel::test_terms::read_word(
            ProgramPoint::at(&before),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let right = crate::kernel::test_terms::read_word(
            ProgramPoint::at(&after),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let read_equality = Proposition::condition_is(
            crate::kernel::test_terms::root_condition::int32_equal(left.clone(), right),
            true,
        );
        let add = |left, right| {
            crate::kernel::test_terms::binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                left,
                right,
            )
        };
        let rearranged = Proposition::condition_is(
            crate::kernel::test_terms::root_condition::int32_equal(
                add(left.clone(), crate::kernel::test_terms::int32_literal(1)),
                add(crate::kernel::test_terms::int32_literal(1), left),
            ),
            true,
        );
        let ((resolved, cancelled), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                (computes_leaf(&read_equality), computes_leaf(&rearranged))
            });
        assert!(!resolved);
        assert!(cancelled);
        costs.push(work);
        assert!(!computes_leaf(&Proposition::MemoryLoadable {
            point: Default::default(),
            memory: before.memory().clone(),
            base: pointer,
            bytes: crate::kernel::StoredMachineTerm::from(5),
            wide: false,
        }));
    }
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work == costs[0]),
        "{costs:?}"
    );
}

#[test]
fn monomial_normalization_work_tracks_written_factors() {
    let samples = [4, 16, 64].map(|size| {
        let factors = (0..size)
            .map(|n| IntegerTerm::var(Variable(880000 + n)))
            .collect::<Vec<_>>();
        let product =
            |values: Vec<IntegerTerm>| values.into_iter().reduce(IntegerTerm::multiply).unwrap();
        let a = product(factors.clone());
        let b = product(factors.into_iter().rev().collect());
        let condition: [SharedIntegerTerm; 2] = [a.clone().into(), b.clone().into()];
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            integer_linear_comparison(IntegerComparisonOperator::Equal, condition.each_ref())
        });
        assert_eq!(result, Some(true));
        assert_ne!(
            integer_linear_comparison(
                IntegerComparisonOperator::Equal,
                [
                    &a.into(),
                    &IntegerTerm::add(b, IntegerTerm::constant_i64(1)).into()
                ]
            ),
            Some(true)
        );
        work
    });
    assert!(samples.windows(2).all(|p| p[1] <= 6 * p[0]), "{samples:?}");
}

#[test]
fn distribution_check_is_one_local_step_and_never_expands_a_polynomial() {
    let [a, b, c, d]: [IntegerTerm; 4] =
        std::array::from_fn(|n| IntegerTerm::var(Variable(881000 + n as u64)));
    let mul = IntegerTerm::multiply;
    let add = IntegerTerm::add;
    let step: [SharedIntegerTerm; 2] = [
        mul(add(a.clone(), b.clone()), c.clone()).into(),
        add(mul(a.clone(), c.clone()), mul(b.clone(), c)).into(),
    ];
    assert!(integer_distribution_step(step.each_ref()));
    // Surface evaluation retains raw arithmetic nodes, including products
    // by one. The local rule must retain that same representation.
    let factor = IntegerTerm::Add(a.clone().into(), IntegerTerm::constant_i64(2).into());
    let raw_step: [SharedIntegerTerm; 2] = [
        IntegerTerm::Multiply(
            IntegerTerm::Add(a.clone().into(), IntegerTerm::constant_i64(1).into()).into(),
            factor.clone().into(),
        )
        .into(),
        IntegerTerm::Add(
            IntegerTerm::Multiply(a.clone().into(), factor.clone().into()).into(),
            IntegerTerm::Multiply(IntegerTerm::constant_i64(1).into(), factor.into()).into(),
        )
        .into(),
    ];
    assert!(integer_distribution_step(raw_step.each_ref()));
    let full: [SharedIntegerTerm; 2] = [
        mul(add(a.clone(), b.clone()), add(a.clone(), d.clone())).into(),
        add(
            add(mul(a.clone(), a.clone()), mul(a.clone(), d.clone())),
            add(mul(b.clone(), a), mul(b, d)),
        )
        .into(),
    ];
    assert!(!integer_distribution_step(full.each_ref()));
    assert_eq!(
        integer_linear_comparison(IntegerComparisonOperator::Equal, full.each_ref()),
        None
    );
}

#[test]
fn integer_normalization_uses_intrinsic_widenings_with_linear_work() {
    use crate::kernel::{MachineCastSpelling, MachineIntegerType as Ty};
    fn observation(variable: u64, destination: Ty) -> IntegerTerm {
        let value = crate::kernel::test_terms::machine_variable(Ty::UInt8, Variable(variable));
        let value = if destination == Ty::UInt8 {
            value
        } else {
            crate::kernel::KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                Ty::UInt8,
                destination,
                value,
            )
        };
        crate::kernel::test_terms::integer_observation(destination, value).unwrap()
    }
    let samples = [4, 16, 64].map(|size| {
        let mut left = IntegerTerm::constant_i64(0);
        let mut right = IntegerTerm::constant_i64(0);
        for index in 0..size {
            let variable = 882000 + index;
            left = IntegerTerm::add(
                left,
                IntegerTerm::multiply(
                    IntegerTerm::constant_i64(2),
                    observation(variable, Ty::Int32),
                ),
            );
            let narrow = observation(variable, Ty::UInt8);
            right = IntegerTerm::add(right, IntegerTerm::add(narrow.clone(), narrow));
        }
        let condition: [SharedIntegerTerm; 2] = [left.into(), right.into()];
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            integer_linear_comparison(IntegerComparisonOperator::Equal, condition.each_ref())
        });
        assert_eq!(result, Some(true));
        work
    });
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 6 * pair[0] + 8),
        "{samples:?}"
    );
    // Converting the same byte to a signed byte may change its value.
    let narrowing: [SharedIntegerTerm; 2] = [
        observation(883000, Ty::Int8).into(),
        observation(883000, Ty::UInt8).into(),
    ];
    assert_ne!(
        integer_linear_comparison(IntegerComparisonOperator::Equal, narrowing.each_ref()),
        Some(true)
    );
}

fn integer_leaf(left: IntegerTerm, right: IntegerTerm) -> Proposition {
    Proposition::condition_is(
        IntegerComparisonOperator::Equal.written(left.into(), right.into()),
        true,
    )
}

/// `close()`'s leaf distributes a literal coefficient over a written sum.
/// Its work follows the written sum, one node at a time.
#[test]
fn literal_scaled_sum_leaf_work_grows_linearly() {
    let samples = [16u64, 64, 256].map(|size| {
        let atoms = (0..size)
            .map(|n| IntegerTerm::var(Variable(884000 + n)))
            .collect::<Vec<_>>();
        let scale = || IntegerTerm::constant_i64(3826);
        let sum = atoms.iter().cloned().reduce(IntegerTerm::add).unwrap();
        let left = IntegerTerm::multiply(scale(), sum);
        let right = atoms
            .iter()
            .map(|atom| IntegerTerm::multiply(atom.clone(), scale()))
            .reduce(IntegerTerm::add)
            .unwrap();
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            computes_leaf(&integer_leaf(left.clone(), right.clone()))
        });
        assert!(proved, "size {size}");
        let off_by_one = IntegerTerm::add(right, IntegerTerm::constant_i64(1));
        assert!(!computes_leaf(&integer_leaf(left, off_by_one)));
        work
    });
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 5 * pair[0] + 16),
        "{samples:?}"
    );
}

/// A product of symbolic factors whose last factor is a sum is one monomial
/// with the sum as an opaque factor, at every nesting depth: the leaf never
/// distributes it, so its work follows the written nodes.
#[test]
fn nested_monomial_times_sum_leaf_work_grows_linearly() {
    let samples = [4u64, 16, 64].map(|depth| {
        let var = |n: u64| IntegerTerm::var(Variable(885000 + n));
        let mut inner = var(0);
        let (mut left, mut right) = (inner.clone(), inner.clone());
        for level in 1..=depth {
            let (y, z) = (var(2 * level), var(2 * level + 1));
            let step = IntegerTerm::add(inner.clone(), IntegerTerm::constant_i64(1));
            left = IntegerTerm::multiply(IntegerTerm::multiply(y.clone(), z.clone()), step.clone());
            right = IntegerTerm::multiply(step, IntegerTerm::multiply(z, y));
            inner = left.clone();
        }
        let scale = |value: IntegerTerm| IntegerTerm::multiply(IntegerTerm::constant_i64(2), value);
        let left = scale(left);
        let right = IntegerTerm::add(right.clone(), right);
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            computes_leaf(&integer_leaf(left.clone(), right.clone()))
        });
        assert!(proved, "depth {depth}");
        work
    });
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 5 * pair[0] + 16),
        "{samples:?}"
    );
}

/// Repeated squaring shares each factor: `p_k = p_(k-1) * p_(k-1)` has 2^k
/// occurrences of `x` but k + 1 nodes. The leaf counts multiplicities once per
/// shared node, so its work follows the nodes, not the occurrences.
#[test]
fn shared_squaring_leaf_work_follows_shared_nodes() {
    let samples = [8u32, 32, 128].map(|depth| {
        let x = IntegerTerm::var(Variable(886000));
        let y = IntegerTerm::var(Variable(886001));
        let mut p = x.clone();
        for _ in 0..depth {
            p = IntegerTerm::multiply(p.clone(), p);
        }
        let left = IntegerTerm::multiply(p.clone(), y.clone());
        let right = IntegerTerm::multiply(y.clone(), p.clone());
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            computes_leaf(&integer_leaf(left.clone(), right.clone()))
        });
        assert!(proved, "depth {depth}");
        // One more factor of `x` is a different monomial.
        let other = IntegerTerm::multiply(IntegerTerm::multiply(y, p), x);
        assert!(!computes_leaf(&integer_leaf(left, other)));
        work
    });
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 6 * pair[0] + 16),
        "{samples:?}"
    );
}
