use super::*;
use crate::kernel::test_terms::{int32_literal, int32_value, int32_var};

#[test]
fn integer_comparison_match_shape_scales_with_explicit_fields() {
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer; size]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Integer(IntegerTerm::constant_i64(1)); size],
        };
        let bindings: Vec<_> = (0..size)
            .map(|offset| {
                AlgebraicValue::Integer(IntegerTerm::var(Variable(991920 + offset as u64)))
            })
            .collect();
        let AlgebraicValue::Integer(last) = bindings.last().unwrap() else {
            unreachable!()
        };
        let body = IntegerTerm::Add(last.clone().into(), last.clone().into());
        let native = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                bindings,
                binding_names: Default::default(),
                body: body.into(),
            }],
        };
        let matched =
            KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap();
        let (retained, work) = crate::instrumentation::measure_deterministic_work(|| {
            matched.retains_known_integer_comparison()
        });
        assert!(retained);
        assert!(work <= 4 * size + 16, "size={size}, work={work}");
    }
}

#[test]
fn common_match_rewrite_shares_arm_bodies_without_machine_exports() {
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut body =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(991920));
        for _ in 0..size {
            body = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [body.clone(), body],
            );
        }
        let scrutinee = KernelTermImport::default().argument(&PureFunctionArgument::algebraic(
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]),
        ));
        let arms = (0..size)
            .map(|_| {
                (
                    KernelMatchArm {
                        variant: "Arm".into(),
                        binding_names: Default::default(),
                        bindings: vec![KernelTerm::variable(
                            KernelType::Program(ProgramType::Int32),
                            Variable(991921),
                        )],
                    },
                    body.clone(),
                )
            })
            .collect();
        let matched =
            KernelMatch::new(KernelType::Program(ProgramType::Int32), scrutinee, arms).unwrap();
        let from = int32_var(Variable(991922));
        let to = int32_var(Variable(991923));
        let mut rewrite = TermRewrite::for_bits(&from, &to);
        let exports = KernelTermExport::machine_export_count();
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite.retained_match(&matched));
        assert_eq!(result.unwrap(), matched);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 150 * size + 300, "size={size}, work={work}");
    }
}

#[test]
fn common_match_reduction_retains_shared_machine_body() {
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(int32_value(int32_var(Variable(
                991924,
            ))))],
        };
        let mut body =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(991921));
        for _ in 0..size {
            body = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [body.clone(), body],
            );
        }
        let matched = KernelMatch::new(
            KernelType::Program(ProgramType::Int32),
            KernelTermImport::default().argument(&PureFunctionArgument::algebraic(scrutinee)),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings: vec![KernelTerm::variable(
                        KernelType::Program(ProgramType::Int32),
                        Variable(991921),
                    )],
                },
                body,
            )],
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let algebraic_exports = KernelTermExport::algebraic_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::empty().reduce_retained_match(&matched)
        });
        let mut result = result.unwrap().unwrap();
        for _ in 0..size {
            let KernelTermNode::MachineBinary { arguments, .. } = result.node() else {
                panic!("retained arithmetic")
            };
            assert_eq!(arguments[0].id(), arguments[1].id());
            result = arguments[0].clone();
        }
        assert!(matches!(
            result.node(),
            KernelTermNode::Variable(variable) if *variable == Variable(991924)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(
            KernelTermExport::algebraic_export_count(),
            algebraic_exports
        );
        assert!(work <= 150 * size + 300, "size={size}, work={work}");
    }
}

#[test]
fn retained_algebraic_match_rewrite_keeps_shared_nested_bodies() {
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut native = KernelMatch::test_scrutinee(vec![]);
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
            AlgebraicVariantType {
                name: "Arm".into(),
                fields: vec![],
            },
            AlgebraicVariantType {
                name: "Other".into(),
                fields: vec![],
            },
        ]
        .into();
        native.algebraic_type.variants = variants.clone();
        native.algebraic_type.schemas = std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from(
            [(native.algebraic_type.value_type(), variants)],
        )));
        let ty = KernelType::Algebraic(native.algebraic_type.clone());
        let leaf = KernelTermImport::default().argument(&PureFunctionArgument::algebraic(native));
        let mut root = leaf.clone();
        for _ in 0..size {
            let arm = KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
            };
            let mut other = arm.clone();
            other.variant = "Other".into();
            root = KernelMatch::new(
                ty.clone(),
                leaf.clone(),
                vec![(arm, root.clone()), (other, root)],
            )
            .unwrap()
            .into_term();
        }
        let KernelTermNode::Match(matched) = root.node() else {
            unreachable!()
        };
        let from = int32_var(Variable(991995));
        let to = int32_literal(7);
        let mut rewrite = TermRewrite::for_bits(&from, &to);
        let exports = KernelTermExport::algebraic_export_count();
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| rewrite.retained_match(matched));
        assert_eq!(result.unwrap().into_term(), root);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(work < 100 * size + 100, "size={size}, work={work}");
    }
}

#[test]
fn machine_match_guard_carriers_keep_both_reads_and_visit_shared_bodies_once() {
    for exact_first in [false, true] {
        for depth in [1, 4, 16] {
            let _session = VerificationSession::enter();
            let format = MachineIntegerType::Int32;
            let ty = KernelType::Program(ProgramType::Int32);
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let cell = Address::symbolic(Variable(992071));
            let [first, mut body] = [exact_first, !exact_first].map(|exact| {
                let selected = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                KernelTerm::shared_scalar_read_descriptor(
                    format,
                    &selected,
                    cell.shared(),
                    LoadKind::Int32,
                )
            });
            let datatype =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
            let scrutinee = KernelConstructor {
                algebraic_type: datatype.algebraic_type,
                variant: "Arm".into(),
                fields: vec![first],
            }
            .into_term();
            let binding = Variable(992072);
            for _ in 0..depth {
                body = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [body.clone(), body],
                );
            }
            let matched = KernelMatch::new(
                ty.clone(),
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![KernelTerm::variable(ty, binding)],
                        binding_names: Default::default(),
                    },
                    body,
                )],
            )
            .unwrap()
            .into_term();
            let guard = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [matched, KernelTerm::written_machine_literal(format, 7)],
            ))
            .unwrap();
            let fact = Proposition::condition_is(guard, true);
            let mut collector = IntegerSubstitutionVariableCollector::checked();
            collector.collect_read_terms();
            let exports = KernelTermExport::machine_export_count();
            let (_, work) =
                crate::instrumentation::measure_deterministic_work(|| collector.collect(&fact));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 10 * depth + 80, "depth={depth}, work={work}");
            let mut variables = BTreeSet::new();
            collector.extend_into(&mut variables);
            assert!(variables.contains(&binding));
            let mut reads = collector.take_read_inputs();
            for exact in [exact_first, !exact_first] {
                let (read, kind) = reads.next().unwrap();
                assert_eq!(kind, LoadKind::Int32);
                assert_eq!(read.parts().0.is_exact_read(), exact);
                assert_eq!(read.parts().1, cell.shared());
            }
            assert!(reads.next().is_none());
        }
    }
}

/// `match Arm(field) { Arm(x) => (x + 0) + (x + 1) + .. }` with `uses`
/// occurrences of `x`, where `field` is a sum of `size` distinct variables.
fn integer_field_match(size: usize, uses: usize) -> KernelMatch {
    let mut field = IntegerTerm::var(Variable(997_000));
    for offset in 1..size as u64 {
        field = IntegerTerm::Add(
            IntegerTerm::var(Variable(997_000 + offset)).into(),
            field.into(),
        );
    }
    let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
    scrutinee.node = AlgebraicTermNode::Constructor {
        variant: "Arm".into(),
        fields: vec![AlgebraicValue::Integer(field)],
    };
    let binder = IntegerTerm::var(Variable(996_999));
    let mut body = IntegerTerm::Add(binder.clone().into(), IntegerTerm::constant_i64(0).into());
    for offset in 1..uses as i64 {
        let used = IntegerTerm::Add(
            binder.clone().into(),
            IntegerTerm::constant_i64(offset).into(),
        );
        body = IntegerTerm::Add(used.into(), body.into());
    }
    let native = IntegerTerm::AlgebraicMatch {
        scrutinee: Box::new(scrutinee),
        arms: vec![AlgebraicIntegerMatchArm {
            variant: "Arm".into(),
            bindings: vec![AlgebraicValue::Integer(binder)],
            binding_names: Default::default(),
            body: body.into(),
        }],
    };
    KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap()
}

#[test]
fn substituting_a_large_integer_field_costs_the_same_per_use_at_any_field_size() {
    const FEW: usize = 1;
    const MANY: usize = 9;
    let per_use = [4, 16, 64].map(|size| {
        let work = [FEW, MANY].map(|uses| {
            let _session = VerificationSession::enter();
            let matched = integer_field_match(size, uses);
            let (reduced, work) = crate::instrumentation::measure_deterministic_work(|| {
                TermRewrite::empty().reduce_retained_match(&matched)
            });
            assert!(reduced.unwrap().is_some(), "size={size}, uses={uses}");
            work
        });
        (work[1] - work[0]) / (MANY - FEW)
    });
    assert!(
        per_use.windows(2).all(|pair| pair[0] == pair[1]),
        "work per use grew with field size: {per_use:?}"
    );
}

/// `match Arm(field) { Arm(x) => Pair(x, Pair(x, .. x)) }` with `uses`
/// occurrences of `x`, where `field` is `Node` nested `size` deep.
fn algebraic_field_match(size: usize, uses: usize) -> KernelMatch {
    let chain_key = AlgebraicValueType::Algebraic {
        name: "Chain".into(),
        arguments: vec![],
    };
    let chain_variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "Empty".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Node".into(),
            fields: vec![chain_key.clone()],
        },
        AlgebraicVariantType {
            name: "Pair".into(),
            fields: vec![chain_key.clone(), chain_key.clone()],
        },
    ]
    .into();
    let mut outer = KernelMatch::test_scrutinee(vec![chain_key.clone()]);
    let mut schemas = BTreeMap::from([(chain_key.clone(), chain_variants.clone())]);
    schemas.insert(
        outer.algebraic_type.value_type(),
        outer.algebraic_type.variants.clone(),
    );
    let schemas = std::sync::Arc::new(AlgebraicSchemas::new(schemas));
    outer.algebraic_type.schemas = schemas.clone();
    let chain = AlgebraicType {
        rigid: false,
        name: "Chain".into(),
        arguments: vec![],
        variants: chain_variants,
        schemas,
    };
    let constructor = |variant: &str, fields: Vec<AlgebraicTerm>| AlgebraicTerm {
        algebraic_type: chain.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: variant.into(),
            fields: fields.into_iter().map(AlgebraicValue::Algebraic).collect(),
        },
    };
    let mut field = constructor("Empty", vec![]);
    for _ in 0..size {
        field = constructor("Node", vec![field]);
    }
    outer.node = AlgebraicTermNode::Constructor {
        variant: "Arm".into(),
        fields: vec![AlgebraicValue::Algebraic(field)],
    };
    let binder = AlgebraicTerm {
        algebraic_type: chain.clone(),
        node: AlgebraicTermNode::Variable(Variable(996_998)),
    };
    let mut body = binder.clone();
    for _ in 1..uses {
        body = constructor("Pair", vec![binder.clone(), body]);
    }
    let mut import = KernelTermImport::default();
    let ty = KernelType::Algebraic(chain);
    KernelMatch::new(
        ty.clone(),
        import.algebraic(&outer),
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![import.match_field(&AlgebraicValue::Algebraic(binder))],
                binding_names: Default::default(),
            },
            import.algebraic(&body),
        )],
    )
    .unwrap()
}

#[test]
fn substituting_a_large_algebraic_field_costs_the_same_per_use_at_any_field_size() {
    const FEW: usize = 1;
    const MANY: usize = 9;
    let per_use = [4, 16, 64].map(|size| {
        let work = [FEW, MANY].map(|uses| {
            let _session = VerificationSession::enter();
            let matched = algebraic_field_match(size, uses);
            let (reduced, work) = crate::instrumentation::measure_deterministic_work(|| {
                TermRewrite::empty().reduce_retained_match(&matched)
            });
            assert!(reduced.unwrap().is_some(), "size={size}, uses={uses}");
            work
        });
        (work[1] - work[0]) / (MANY - FEW)
    });
    assert!(
        per_use.windows(2).all(|pair| pair[0] == pair[1]),
        "work per use grew with field size: {per_use:?}"
    );
}
