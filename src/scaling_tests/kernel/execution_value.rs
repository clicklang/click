use super::*;

#[test]
fn retained_execution_handoffs_do_not_walk_the_value_dag() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let leaf = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(998241));
        let mut root = leaf.clone();
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root, leaf.clone()],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut outcome = ExpressionOutcome::Value(ExecutionValue::from(root.clone()));
            for _ in 0..32 {
                outcome = outcome.map_value(|value| value.clone());
            }
            let ExpressionOutcome::Value(value) = outcome else {
                unreachable!()
            };
            assert_eq!(value.program_type(), ProgramType::UInt32);
            let (_, MachineOperandView::Shared(selected)) = value.machine().unwrap() else {
                panic!("shared operand")
            };
            assert_eq!(selected, &root);
            value
        });
        assert_eq!(value, ExecutionValue::Shared(root));
        assert_eq!(
            work, 0,
            "handoffs must not visit the selected DAG at size {size}"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn retaining_pointer_read_results_ignores_unrelated_read_definitions() {
    for unrelated in [0, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        for n in 0..unrelated {
            memory.symbolic_pointer_load_here(
                &Address::symbolic(Variable(1019000 + n)),
                ProgramType::Int32Pointer,
            );
        }
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let values = (0..size)
                .map(|n| {
                    memory.symbolic_pointer_load_here(
                        &Address::symbolic(Variable(1020000 + n)),
                        ProgramType::Int32Pointer,
                    )
                })
                .collect::<Vec<_>>();
            let exports = KernelTermExport::machine_export_count();
            let (retained, work) = crate::instrumentation::measure_deterministic_work(|| {
                values
                    .into_iter()
                    .map(ExecutionValue::retain_native)
                    .collect::<Vec<_>>()
            });
            assert!(retained.iter().all(|value| matches!(
                value.shared().map(KernelTerm::node),
                Some(KernelTermNode::PointerRead { .. })
            )));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(
                work <= 64 * size as usize,
                "size={size} unrelated={unrelated} work={work}"
            );
            samples.push(work);
        }
        for pair in samples.windows(2) {
            assert!(pair[1] <= pair[0] * 5, "{samples:?}");
        }
    }
}

#[test]
fn pointer_branch_handoffs_retain_selected_dags_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let value = Pointer::new(
        Address::symbolic(Variable(1026300)),
        ProgramType::Int32Pointer,
    )
    .into_shared();
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(1026301 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut argument =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1026900));
            for _ in 0..size {
                argument = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [argument.clone(), argument],
                );
            }
            let root = KernelTerm::shared_pointer_call(
                KernelTerm::checked_call(
                    KernelType::Program(ProgramType::Int32Pointer),
                    "selected".into(),
                    vec![argument],
                ),
                value.clone(),
            );
            let exports = KernelTermExport::machine_export_count();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut value = ExecutionValue::Shared(root.clone());
                for _ in 0..32 {
                    value = value.retain_pointer_result();
                }
                value
            });
            assert_eq!(result.shared(), Some(&root));
            assert_eq!(work, 0, "size={size} unrelated={unrelated}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn pointer_local_bindings_preserve_prepared_dags_at_constant_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let payload = Pointer::new(
        Address::symbolic(Variable(1027200)),
        ProgramType::Int32Pointer,
    )
    .into_shared();
    for unrelated in [0, 128, 512] {
        let mut state = ExecutionState::new();
        for n in 0..unrelated {
            state.locals.set_typed(
                format!("unrelated_{n}"),
                crate::kernel::test_terms::int32_literal_value(n),
                ProgramType::Int32,
            );
        }
        // The binding's cell admits its named block once per state.
        state.locals.set_retained_typed_with_all_qualifiers(
            "selected",
            ExecutionValue::Shared(KernelTerm::shared_pointer_value(payload.clone())),
            ProgramType::Int32Pointer,
            false,
            false,
            false,
            false,
        );
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let mut argument =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1027201));
            for _ in 0..size {
                argument = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [argument.clone(), argument],
                );
            }
            let root = KernelTerm::shared_pointer_call(
                KernelTerm::checked_call(
                    KernelType::Program(ProgramType::Int32Pointer),
                    "local_source".into(),
                    vec![argument],
                ),
                payload.clone(),
            );
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for n in 0..32 {
                    state.locals.set_retained_typed_with_all_qualifiers(
                        "selected",
                        ExecutionValue::Shared(root.clone()),
                        ProgramType::Int32Pointer,
                        false,
                        n % 2 == 0,
                        false,
                        n % 3 == 0,
                    );
                    assert!(matches!(
                        state
                            .locals
                            .get("selected")
                            .unwrap()
                            .shared()
                            .unwrap()
                            .node(),
                        KernelTermNode::PointerCall { .. }
                    ));
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work < 4096, "size={size} unrelated={unrelated} work={work}");
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work == samples[0]),
            "{samples:?}"
        );
    }
}

#[test]
fn retained_pointer_cells_do_not_export_prepared_dags_or_scan_sibling_cells() {
    for unrelated in [0, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        for n in 0..unrelated {
            memory = memory.store(
                SymbolicMemory::local_pointer(format!("unrelated_pointer_cell_{n}")),
                crate::kernel::test_terms::int32_literal_value(n),
            );
        }
        for size in [16, 64, 256] {
            let mut argument =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1027700));
            for _ in 0..size {
                argument = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [argument.clone(), argument],
                );
            }
            let pointer = Pointer::new(
                Address::symbolic(Variable(1027701 + size)),
                ProgramType::Int32Pointer,
            );
            let root = KernelTerm::shared_pointer_call(
                KernelTerm::checked_call(
                    KernelType::Program(ProgramType::Int32Pointer),
                    "stored".into(),
                    vec![argument],
                ),
                pointer.shared().clone(),
            );
            let address = SymbolicMemory::local_pointer(format!("selected_{size}"));
            let exports = KernelTermExport::machine_export_count();
            let (stored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let stored = memory
                    .clone()
                    .store_retained(address.clone(), root.clone().into());
                for _ in 0..16 {
                    assert_eq!(
                        stored.known_retained_value(&address).unwrap().shared(),
                        Some(&root)
                    );
                }
                stored
            });
            assert_eq!(
                stored.known_retained_value(&address).unwrap().shared(),
                Some(&root)
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 128, "size={size} unrelated={unrelated} work={work}");
        }
    }
}

#[test]
fn boolean_storage_handoffs_do_not_walk_expression_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = KernelTerm::variable(KernelType::Bool, Variable(999510));
        let mut root = leaf.clone();
        for index in 0..size {
            root = KernelTerm::boolean_if([
                KernelTerm::variable(KernelType::Bool, Variable(999511 + index as u64)),
                root,
                leaf.clone(),
            ]);
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..32 {
                let value = ExecutionValue::Shared(root.clone());
                assert!(value.pointer().is_none());
                let stored = StoredExecutionValue::from(value);
                assert_eq!(stored.clone().into_value().shared(), Some(&root));
                let cell = StoredMemoryValue::from(stored.into_value());
                assert_eq!(cell.into_value().shared(), Some(&root));
            }
        });
        assert_eq!(work, 0, "size={size}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn float_local_handoffs_retain_growing_shared_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let mut root = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1008301),
            );
            for _ in 0..size {
                root = KernelTerm::float_binary(
                    format,
                    FloatBinaryOperator::Add,
                    [root.clone(), root],
                )
                .unwrap();
            }
            let exports = KernelTermExport::float_export_count();
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut state = ExecutionState::new();
                state.locals.set_retained_typed_with_all_qualifiers(
                    "x",
                    ExecutionValue::Shared(root.clone()),
                    format.program_type(),
                    false,
                    false,
                    false,
                    false,
                );
                let stored = state.locals.get("x").unwrap().clone();
                assert_eq!(stored.shared(), Some(&root));
                let separate = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                assert_eq!(stored, stored.clone());
                assert_eq!(stored, separate);
                assert_eq!(stored.cmp(&separate), std::cmp::Ordering::Equal);
                assert_eq!(stored.into_value().shared(), Some(&root));
            });
            assert!(work <= 100, "size={size}, work={work}");
            assert_eq!(KernelTermExport::float_export_count(), exports);
        }
    }
}

#[test]
fn float_memory_carriers_retain_growing_shared_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let mut root = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1008400),
            );
            for _ in 0..size {
                root = KernelTerm::float_binary(
                    format,
                    FloatBinaryOperator::Add,
                    [root.clone(), root],
                )
                .unwrap();
            }
            let exports = KernelTermExport::float_export_count();
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..32 {
                    let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
                    assert_eq!(cell.program_type(), format.program_type());
                    assert_eq!(cell.clone().into_value().shared(), Some(&root));
                    assert_eq!(cell.into_value().shared(), Some(&root));
                }
            });
            assert_eq!(work, 0, "size={size}");
            assert_eq!(KernelTermExport::float_export_count(), exports);
        }
    }
}

#[test]
fn machine_storage_keys_hash_growing_shared_operands_without_native_output() {
    use std::hash::{Hash, Hasher};
    let mut previous = None;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let atom = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(998650));
        let mut root = atom.clone();
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                [root, atom.clone()],
            );
        }
        let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut hash);
            hash.finish()
        });
        let (_, repeated) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..32 {
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hash);
                assert_eq!(value.cmp(&value.clone()), std::cmp::Ordering::Equal);
            }
        });
        assert_eq!(
            repeated, 0,
            "warm key operations inspect no operand prefixes"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(value.shared(), Some(&root));
        if let Some(previous) = previous {
            assert!(work <= 5 * previous, "{previous} -> {work}");
        }
        previous = Some(work);
    }
}

#[test]
fn boolean_storage_keys_keep_growing_connectives_shared() {
    use std::hash::{Hash, Hasher};
    let mut previous = None;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let atom = KernelTerm::variable(KernelType::Bool, Variable(998660));
        let other = KernelTerm::variable(KernelType::Bool, Variable(998661));
        let mut root = atom.clone();
        for _ in 0..size {
            root = KernelTerm::boolean_if_raw([atom.clone(), root, other.clone()]);
        }
        assert!(!root.has_cached_native_argument());
        let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut hash);
            hash.finish()
        });
        let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..32 {
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hash);
            }
        });
        assert_eq!(warm, 0);
        assert!(
            !root.has_cached_native_argument(),
            "key operations must not cache the native Boolean tree"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        if let Some(previous) = previous {
            assert!(work <= 5 * previous, "{previous} -> {work}");
        }
        previous = Some(work);
    }
}

#[test]
fn float_storage_keys_keep_growing_operands_shared() {
    use std::hash::{Hash, Hasher};
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let mut previous = None;
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let atom =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(998680));
            let mut root = atom.clone();
            for _ in 0..size {
                root = KernelTerm::float_binary(
                    format,
                    FloatBinaryOperator::Add,
                    [root, atom.clone()],
                )
                .unwrap();
            }
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
            let exports = KernelTermExport::float_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                stored.hash(&mut hash);
                hash.finish()
            });
            let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..32 {
                    let mut hash = std::collections::hash_map::DefaultHasher::new();
                    stored.hash(&mut hash);
                }
            });
            assert_eq!(warm, 0);
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            if let Some(previous) = previous {
                assert!(work <= 5 * previous, "{previous} -> {work}");
            }
            previous = Some(work);
        }
    }
}
#[test]
fn boolean_storage_key_work_is_independent_of_prior_verifications() {
    use std::hash::Hash;
    for size in [16, 64, 256] {
        let atom = KernelTerm::variable(KernelType::Bool, Variable(998710));
        let other = KernelTerm::variable(KernelType::Bool, Variable(998711));
        let mut root = atom.clone();
        for _ in 0..size {
            root = KernelTerm::boolean_if_raw([atom.clone(), root, other.clone()]);
        }
        let mut cold = Vec::new();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hash);
            });
            cold.push(work);
            let _nested = crate::kernel::VerificationSession::enter();
            let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
                let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hash);
            });
            assert_eq!(warm, 0, "nested verification retains its parent's memo");
        }
        assert!(cold[0] > 0);
        assert_eq!(
            cold[0], cold[1],
            "size={size}: session work must not inherit an earlier key cache"
        );
    }
}
#[test]
fn float_storage_key_work_is_independent_of_prior_verifications() {
    use std::hash::Hash;
    for size in [16, 64, 256] {
        let atom =
            KernelTerm::variable(KernelType::Program(ProgramType::Float64), Variable(998715));
        let mut root = atom.clone();
        for _ in 0..size {
            root = KernelTerm::float_binary(
                KernelFloatType::Float64,
                FloatBinaryOperator::Add,
                [root, atom.clone()],
            )
            .unwrap();
        }
        let mut cold = Vec::new();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hash);
            });
            cold.push(work);
            let _nested = crate::kernel::VerificationSession::enter();
            let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
                let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                let mut hash = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hash);
            });
            assert_eq!(warm, 0, "nested verification retains its parent's memo");
        }
        assert!(cold[0] > 0);
        assert_eq!(
            cold[0], cold[1],
            "size={size}: session work must not inherit an earlier key cache"
        );
    }
}

#[test]
fn algebraic_storage_keys_keep_growing_dags_shared_and_session_scoped() {
    use std::hash::Hash;
    let mut previous = None;
    for size in [16, 64, 256] {
        let native = KernelMatch::test_scrutinee(vec![]);
        let mut root = KernelTermImport::default().algebraic(&native);
        for _ in 0..size {
            root = KernelConstructor {
                algebraic_type: native.algebraic_type.clone(),
                variant: "Shared".into(),
                fields: vec![root.clone(), root],
            }
            .into_term();
        }
        let mut cold = Vec::new();
        let exports = KernelTermExport::algebraic_export_count();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                value.hash(&mut std::collections::hash_map::DefaultHasher::new());
            });
            cold.push(work);
            let _nested = crate::kernel::VerificationSession::enter();
            let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
                let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                for _ in 0..32 {
                    value.hash(&mut std::collections::hash_map::DefaultHasher::new());
                }
            });
            assert_eq!(warm, 0);
        }
        assert!(cold[0] > 0);
        assert_eq!(cold[0], cold[1]);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        assert!(!root.has_cached_native_argument());
        if let Some(previous) = previous {
            assert!(cold[0] <= 5 * previous, "{previous} -> {}", cold[0]);
        }
        previous = Some(cold[0]);
    }
}

/// Two producers of one logical algebraic value build distinct term DAGs.
/// Their storage keys are hash-consed, so equality and ordering between them
/// are a pointer comparison at every size, and a value that differs in one
/// leaf is told apart without a walk proportional to the shared part.
#[test]
fn algebraic_storage_comparison_is_constant_for_equal_dags() {
    use std::hash::Hash;
    let mut previous_miss = None;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let native = KernelMatch::test_scrutinee(vec![]);
        // Two producers of one logical pointer: their handles, and so the
        // two roots, are distinct. A third root differs in its leaf.
        let pointer = |variable| {
            Pointer::new(
                Address::symbolic(Variable(variable)),
                ProgramType::Int32Pointer,
            )
        };
        let mut roots = [pointer(998740), pointer(998740), pointer(998741)].map(|pointer| {
            KernelConstructor {
                algebraic_type: native.algebraic_type.clone(),
                variant: "Pointer".into(),
                fields: vec![
                    ExecutionValue::retain_formed_pointer(ProgramValue::Pointer(pointer))
                        .common_operand(),
                ],
            }
            .into_term()
        });
        for _ in 0..size {
            roots = roots.map(|root| {
                KernelConstructor {
                    algebraic_type: native.algebraic_type.clone(),
                    variant: "Shared".into(),
                    fields: vec![root.clone(), root],
                }
                .into_term()
            });
        }
        assert_ne!(roots[0], roots[1]);
        let values = roots.map(|root| StoredExecutionValue::from(ExecutionValue::Shared(root)));
        for value in &values {
            value.hash(&mut std::collections::hash_map::DefaultHasher::new());
        }
        let ((equal, order), work) = crate::instrumentation::measure_deterministic_work(|| {
            (values[0] == values[1], values[0].cmp(&values[1]))
        });
        assert!(equal);
        assert!(order.is_eq());
        assert_eq!(work, 0, "equal keys compare by identity at size {size}");
        let ((equal, order, reverse), miss) =
            crate::instrumentation::measure_deterministic_work(|| {
                (
                    values[0] == values[2],
                    values[0].cmp(&values[2]),
                    values[2].cmp(&values[0]),
                )
            });
        assert!(!equal);
        assert!(!order.is_eq());
        assert_eq!(order, reverse.reverse());
        // The first differing pair is reached through one spine per level.
        if let Some(previous) = previous_miss {
            assert!(miss <= 5 * previous, "{previous} -> {miss}");
        }
        previous_miss = Some(miss);
    }
}

/// A key interned before the session's key memos were cleared is not
/// canonical in the new epoch, so it falls back to the structural comparison
/// and still equals the same value interned afresh.
#[test]
fn algebraic_storage_keys_from_an_earlier_epoch_compare_structurally() {
    use std::hash::Hash;
    let native = KernelMatch::test_scrutinee(vec![]);
    let mut root = KernelTermImport::default().algebraic(&native);
    for _ in 0..16 {
        root = KernelConstructor {
            algebraic_type: native.algebraic_type.clone(),
            variant: "Shared".into(),
            fields: vec![root.clone(), root],
        }
        .into_term();
    }
    let earlier = {
        let _session = crate::kernel::VerificationSession::enter();
        let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
        value.hash(&mut std::collections::hash_map::DefaultHasher::new());
        value
    };
    let _session = crate::kernel::VerificationSession::enter();
    let later = StoredExecutionValue::from(ExecutionValue::Shared(root));
    later.hash(&mut std::collections::hash_map::DefaultHasher::new());
    assert_eq!(earlier, later);
    assert!(earlier.cmp(&later).is_eq());
}

/// Re-keying a constructor whose scalar fields are unchanged and whose
/// algebraic child differs looks each field's key up by term id instead of
/// rebuilding it: one unit per field plus the changed spine, at every width.
#[test]
fn algebraic_storage_rekey_looks_up_unchanged_fields() {
    use std::hash::Hash;
    let mut spine = None;
    for width in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let native = KernelMatch::test_scrutinee(vec![]);
        let pointer = |variable| {
            ExecutionValue::retain_formed_pointer(ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(variable)),
                ProgramType::Int32Pointer,
            )))
            .common_operand()
        };
        let leaf = |variable| {
            KernelConstructor {
                algebraic_type: native.algebraic_type.clone(),
                variant: "Pointer".into(),
                fields: vec![pointer(variable)],
            }
            .into_term()
        };
        let fields = (0..width)
            .map(|index| pointer(998800 + index))
            .collect::<Vec<_>>();
        let wide = |child| {
            let mut fields = fields.clone();
            fields.push(child);
            KernelConstructor {
                algebraic_type: native.algebraic_type.clone(),
                variant: "Shared".into(),
                fields,
            }
            .into_term()
        };
        let key = |root| {
            StoredExecutionValue::from(ExecutionValue::Shared(root))
                .hash(&mut std::collections::hash_map::DefaultHasher::new());
        };
        let (first, second) = (wide(leaf(998790)), wide(leaf(998791)));
        let ((), cold) = crate::instrumentation::measure_deterministic_work(|| key(first));
        let ((), rekey) = crate::instrumentation::measure_deterministic_work(|| key(second));
        // One lookup per unchanged field; the rest is the changed spine and
        // does not grow with the width.
        let overhead = rekey.checked_sub(width as usize).unwrap_or_else(|| {
            panic!("width {width}: re-keying cost {rekey} is below one unit per field")
        });
        assert_eq!(
            *spine.get_or_insert(overhead),
            overhead,
            "width {width}: re-keying cost {rekey} (first key {cold})"
        );
        assert!(
            rekey * 2 < cold,
            "width {width}: {rekey} vs first key {cold}"
        );
    }
}

/// An algebraic call argument imports its kernel root once: keying the same
/// argument, or any clone of it, again costs the same small amount at every
/// argument size, while the first key grows with the argument.
#[test]
fn algebraic_argument_keys_import_once_per_argument() {
    use crate::kernel::execution_value::storage_keys::ArgumentKey;
    let mut repeated = None;
    let mut previous_first = 0;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = KernelMatch::test_scrutinee(vec![]);
        let mut written = leaf.clone();
        for _ in 0..size {
            written = AlgebraicTerm {
                algebraic_type: leaf.algebraic_type.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Arm".into(),
                    fields: vec![AlgebraicValue::Algebraic(written)],
                },
            };
        }
        let argument = PureFunctionArgument::algebraic(written);
        let (key, first) =
            crate::instrumentation::measure_deterministic_work(|| ArgumentKey::native(&argument));
        let (keys, again) = crate::instrumentation::measure_deterministic_work(|| {
            (0..32)
                .map(|_| ArgumentKey::native(&argument.clone()))
                .collect::<Vec<_>>()
        });
        assert!(keys.iter().all(|other| *other == key));
        assert!(first > previous_first, "size {size}: first key {first}");
        previous_first = first;
        assert_eq!(
            *repeated.get_or_insert(again),
            again,
            "size {size}: 32 repeated keys cost {again} (first key {first})"
        );
    }
}

/// Checking a stored call key against the written call compares an algebraic
/// argument by its imported root, imported once per argument: repeating the
/// check costs the same at every argument size.
#[test]
fn call_key_checks_compare_algebraic_arguments_without_reimport() {
    use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
    let mut repeated = None;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = KernelMatch::test_scrutinee(vec![]);
        let mut written = leaf.clone();
        for _ in 0..size {
            written = AlgebraicTerm {
                algebraic_type: leaf.algebraic_type.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Arm".into(),
                    fields: vec![AlgebraicValue::Algebraic(written)],
                },
            };
        }
        let word = OldMachineTerm::ClickFunctionApplication {
            name: "probe".into(),
            arguments: vec![PureFunctionArgument::algebraic(written)],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let key = ScalarStorageKey::native(&word);
        let (matched, again) = crate::instrumentation::measure_deterministic_work(|| {
            (0..32).all(|_| key.matches_native(&word.clone()))
        });
        assert!(matched, "size {size}: the written call matches its own key");
        assert_eq!(
            *repeated.get_or_insert(again),
            again,
            "size {size}: 32 repeated key checks cost {again}"
        );
    }
}

#[test]
fn pointer_storage_keys_keep_growing_offsets_shared_and_session_scoped() {
    use crate::kernel::{KernelAddressOffset, SharedAddress};
    use std::hash::Hash;
    let mut previous = None;
    for size in [16, 64, 256] {
        let value = Pointer::new(
            Address::symbolic(Variable(998760)),
            ProgramType::Int32Pointer,
        )
        .into_shared();
        let mut payload = value.node().clone();
        let index = KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(998761));
        let mut offset = KernelAddressOffset::Int64Scaled {
            value: index,
            byte_width: 8,
            unsigned: false,
        }
        .into_shared()
        .unwrap();
        for _ in 0..size {
            offset = KernelAddressOffset::Add([offset.clone(), offset])
                .into_shared()
                .unwrap();
        }
        payload.address = SharedAddress::new(payload.address.block(), offset);
        payload.provenance = payload.address.clone();
        let root = KernelTerm::shared_pointer_value(SharedPointer::new(payload));
        let exports = KernelTermExport::machine_export_count();
        let mut cold = Vec::new();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                stored.hash(&mut std::collections::hash_map::DefaultHasher::new());
            });
            cold.push(work);
            let _nested = crate::kernel::VerificationSession::enter();
            let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
                let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
                for _ in 0..32 {
                    stored.hash(&mut std::collections::hash_map::DefaultHasher::new());
                }
            });
            assert_eq!(warm, 0);
        }
        assert!(cold[0] > 0);
        assert_eq!(cold[0], cold[1]);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
        if let Some(previous) = previous {
            assert!(cold[0] <= previous * 5, "{previous} -> {}", cold[0]);
        }
        previous = Some(cold[0]);
    }
}

#[test]
fn pointer_storage_comparison_visits_shared_offset_pairs_once() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    use crate::kernel::{KernelAddressOffset, SharedAddress};
    use std::hash::Hash;
    let mut previous = None;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let natives = [CScalarClass::Int, CScalarClass::Char].map(|class| {
            AddressOffset::scaled_int64_node(
                OldMachineTerm::IntegerAddress(
                    Box::new(Address::symbolic(Variable(998765))),
                    crate::kernel::AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                ),
                1,
                true,
            )
        });
        assert_eq!(natives[0], natives[1]);
        let mut offsets = natives.each_ref().map(|native| native.shared().clone());
        assert_ne!(offsets[0], offsets[1]);
        for _ in 0..size {
            offsets = offsets.map(|offset| {
                KernelAddressOffset::Add([offset.clone(), offset])
                    .into_shared()
                    .unwrap()
            });
        }
        let value = Pointer::new(
            Address::symbolic(Variable(998766)),
            ProgramType::Int32Pointer,
        )
        .into_shared();
        let values = offsets.map(|offset| {
            let mut payload = value.node().clone();
            payload.address = SharedAddress::new(payload.address.block(), offset);
            payload.provenance = payload.address.clone();
            StoredExecutionValue::from(ExecutionValue::Shared(KernelTerm::shared_pointer_value(
                SharedPointer::new(payload),
            )))
        });
        let exports = KernelTermExport::machine_export_count();
        for value in &values {
            value.hash(&mut std::collections::hash_map::DefaultHasher::new());
        }
        let (order, work) =
            crate::instrumentation::measure_deterministic_work(|| values[0].cmp(&values[1]));
        assert!(order.is_eq());
        assert!(work > 0);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for value in &values {
            assert!(!value.shared().unwrap().has_cached_native_argument());
        }
        if let Some(previous) = previous {
            assert!(work <= previous * 5, "{previous} -> {work}");
        }
        previous = Some(work);
    }
}

#[test]
fn memory_value_hash_stream_should_scale_with_shared_float_dags() {
    use std::hash::{Hash, Hasher};
    #[derive(Default)]
    struct ByteCount(usize);
    impl Hasher for ByteCount {
        fn finish(&self) -> u64 {
            self.0 as u64
        }
        fn write(&mut self, bytes: &[u8]) {
            self.0 += bytes.len();
        }
    }
    let mut counts = Vec::new();
    for depth in [2, 4, 8] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Float64), Variable(998790));
        for _ in 0..depth {
            root = KernelTerm::float_binary(
                KernelFloatType::Float64,
                FloatBinaryOperator::Add,
                [root.clone(), root],
            )
            .unwrap();
        }
        let local = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
        let mut local_hash = ByteCount::default();
        local.hash(&mut local_hash);
        assert!(!root.has_cached_native_argument());
        let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
        let mut memory_hash = ByteCount::default();
        cell.hash(&mut memory_hash);
        assert!(!root.has_cached_native_argument());
        assert!(
            memory_hash.0 <= 32,
            "cached memory key writes only its fingerprint and family tag"
        );
        eprintln!("depth={depth}: memory hash bytes={}", memory_hash.0);
        counts.push(memory_hash.0);
    }
    assert!(
        counts.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "memory hash input grows faster than the shared DAG: {counts:?}"
    );
}

#[test]
fn memory_float_key_work_is_shared_cached_and_session_scoped() {
    use std::hash::Hash;
    let mut previous = None;
    for size in [4, 16, 64, 256] {
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Float64), Variable(998796));
        for _ in 0..size {
            root = KernelTerm::float_binary(
                KernelFloatType::Float64,
                FloatBinaryOperator::Add,
                [root.clone(), root],
            )
            .unwrap();
        }
        let mut cold = Vec::new();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
            let exports = KernelTermExport::float_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                cell.hash(&mut std::collections::hash_map::DefaultHasher::new())
            });
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            cold.push(work);
            let _nested = crate::kernel::VerificationSession::enter();
            let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..32 {
                    cell.clone()
                        .hash(&mut std::collections::hash_map::DefaultHasher::new());
                }
                StoredMemoryValue::from(ExecutionValue::Shared(root.clone()))
                    .hash(&mut std::collections::hash_map::DefaultHasher::new());
            });
            assert_eq!(warm, 0);
        }
        assert!(cold[0] > 0);
        assert_eq!(cold[0], cold[1]);
        if let Some(previous) = previous {
            assert!(cold[0] <= previous * 5, "{previous} -> {}", cold[0]);
        }
        previous = Some(cold[0]);
    }
}

#[test]
fn numeric_cells_retain_and_hash_shared_word_syntax() {
    use std::hash::Hash;

    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998810));
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (cell, cold) = crate::instrumentation::measure_deterministic_work(|| {
            let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
            cell.hash(&mut std::collections::hash_map::DefaultHasher::new());
            cell
        });
        assert_eq!(cell.value().shared(), Some(&root));
        assert!(cold <= 4 * size + 16, "size={size}, cold={cold}");
        let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
            cell.hash(&mut std::collections::hash_map::DefaultHasher::new());
        });
        assert!(warm <= 4, "size={size}, warm={warm}");
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn retained_complement_in_a_written_sum_preserves_its_shared_operands() {
    use std::hash::Hash;

    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1024923));
        for _ in 0..depth {
            operand = KernelTerm::machine_binary_shared(
                ty,
                MachineBinaryOp::Add,
                [operand.clone(), operand],
            );
        }
        let root =
            KernelTerm::machine_unary_shared(ty, MachineUnaryOp::BitwiseNot, operand.clone());
        let exports = KernelTermExport::machine_export_count();
        let (unary, export_work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTermExport::machine(&root).unwrap()
        });
        assert_eq!(export_work, 1);
        assert_eq!(KernelTermExport::machine_export_count(), exports + 1);
        let sum = OldMachineTerm::written_binary(
            ty,
            MachineBinaryOp::Add,
            unary,
            OldMachineTerm::constant(1),
        );
        let (stored, work) = crate::instrumentation::measure_deterministic_work(|| {
            let stored = KernelTerm::owned_written_machine_operand(ty, sum);
            stored
                .scalar_storage_key()
                .hash(&mut std::collections::hash_map::DefaultHasher::new());
            stored
        });
        assert!(work <= 10 * depth + 64, "depth={depth}, work={work}");
        assert!(!stored.has_cached_native_argument());
        assert!(!operand.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports + 1);
    }
}

#[test]
fn written_xor_normalization_visits_each_shared_branch_once() {
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let var = |id| KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(id));
        let variable = var(1024924);
        let other = var(1024925);
        let mut root = variable.clone();
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::BitwiseXor,
                [root.clone(), root],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTerm::checked_word32_xor(format, root, other.clone())
        });
        assert_eq!(result, other);
        assert!(work <= 8 * depth + 16, "depth={depth}, work={work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn written_comparison_import_visits_shared_arithmetic_once_per_carrier() {
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1024927));
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let written = KernelTermExport::machine(&root).unwrap();
        let zero = OldMachineTerm::literal_word(format, 0);
        let exports = KernelTermExport::machine_export_count();
        let (condition, work) = crate::instrumentation::measure_deterministic_work(|| {
            StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [
                    crate::kernel::MachineOperandView::Old(&written),
                    crate::kernel::MachineOperandView::Old(&zero),
                ],
            )
        });
        assert_eq!(condition.root().unwrap().children()[0], root);
        assert!(work <= 12 * depth + 32, "depth={depth}, work={work}");
        assert_eq!(
            crate::kernel::SharedMachineIntegerTerm::read_free_arithmetic_depth(&written),
            Some(depth + 1),
        );
        assert!(root.matches_native_arithmetic(&written));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
