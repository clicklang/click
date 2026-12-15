// Scaling tests of `src/kernel/proof/fact_keys.rs` (module `memory_state_alpha_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, retained_int32, shared_machine};

#[test]
fn state_alpha_work_ignores_unrelated_heap_size() {
    let make_memory = |unrelated_size| {
        crate::kernel::intern_memory(
            SymbolicMemory::new()
                .with_block("retained_state-alpha", 8)
                .with_block("unrelated-retained_state-alpha", unrelated_size),
        )
    };
    let mut work = Vec::new();
    for unrelated_size in [8, 128, 1024, 8192] {
        let memory = make_memory(unrelated_size);
        let term = fold_body(&memory, Variable(318_001));
        let term = IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(318_000),
            Variable(318_001),
            term,
        );
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            integer_equality_alpha_key(&equality(term)).expect("state alpha key")
        });
        work.push(measured);
    }
    let first = work[0];
    for measured in work.into_iter().skip(1) {
        assert!(
            measured <= first + 8,
            "unrelated heap work: {measured} vs {first}"
        );
    }
}

#[test]
fn state_alpha_registered_load_dags_scale_linearly() {
    let mut work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let (_memory, load) = registered_load_chain(depth);
        let term = IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(321_000),
            Variable(321_001),
            IntegerTerm::Machine(shared_machine(MachineIntegerType::Int32, int32_var(load))),
        );
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            integer_equality_alpha_key(&equality(term)).expect("registered load DAG key")
        });
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3 + 32,
            "registered load work: {work:?}"
        );
    }
}

#[test]
fn state_alpha_registered_load_branching_dags_stay_linear() {
    let mut work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let (_memory, load) = registered_load_branching_chain(depth);
        let term = IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(323_000),
            Variable(323_001),
            IntegerTerm::Machine(shared_machine(MachineIntegerType::Int32, int32_var(load))),
        );
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            integer_equality_alpha_key(&equality(term)).expect("branching load DAG key")
        });
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3 + 32,
            "branching registered load work: {work:?}"
        );
    }
}

#[test]
fn state_alpha_nested_shared_load_dags_scale_linearly() {
    let memory =
        crate::kernel::intern_memory(SymbolicMemory::new().with_block("retained_state-alpha", 8));
    let mut work = Vec::new();
    for depth in [8usize, 16, 32, 64] {
        let item = Variable(315_001);
        let mut body = fold_body(&memory, item);
        for _ in 0..depth {
            let child: SharedIntegerTerm = body.into();
            body = IntegerTerm::Add(child.clone(), child);
        }
        let term = IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(315_000),
            item,
            body,
        );
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            integer_equality_alpha_key(&equality(term)).expect("shared load DAG key")
        });
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(pair[1] <= pair[0] * 3 + 32, "state alpha work: {work:?}");
    }
}

#[test]
fn machine_comparison_alpha_keys_retain_shared_dags() {
    use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, SharedMachineIntegerTerm};
    let samples = [8usize, 32, 96].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let mut term =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(98123));
        for _ in 0..size {
            term = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [term.clone(), term],
            );
        }
        let operand = SharedMachineIntegerTerm::from_shared(format, term).unwrap();
        let proposition = crate::kernel::quantifiers::test_forall(
            crate::kernel::BinderName::written("i"),
            Variable(98123),
            Sort::ProgramInteger(format),
            Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessThan.written(
                    IntegerTerm::Machine(operand.clone()).into(),
                    IntegerTerm::Constant(BigInt::from(100)).into(),
                ),
                true,
            ),
        );
        let (key, work) = crate::instrumentation::measure_deterministic_work(|| {
            proposition_identity_key(&proposition)
        });
        assert!(key.is_some());
        assert!(!operand.has_boxed_operand());
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

/// A narrow comparison keys from its operand roots: the comparison is
/// widened over typed observations, so neither shared operand exports its
/// written word, and the work stays linear in the shared DAG.
#[test]
fn narrow_machine_comparison_alpha_keys_read_operand_roots_without_export() {
    use crate::kernel::{
        CompareRelation, KernelTerm, KernelType, MachineBinaryOp, MachineOperandView,
        StoredConditionTerm,
    };
    let samples = [8usize, 32, 96].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt8;
        let ty = KernelType::Program(format.program_type());
        let mut term = KernelTerm::variable(ty.clone(), Variable(98131));
        for _ in 0..size {
            term = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [term.clone(), term],
            );
        }
        let other = KernelTerm::variable(ty, Variable(98132));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(98133));
        let term = KernelTerm::machine_if_shared(format, [guard, term, other.clone()]);
        let condition = StoredConditionTerm::machine_compare_views(
            format,
            CompareRelation::LessThan,
            [
                MachineOperandView::Shared(&term),
                MachineOperandView::Shared(&other),
            ],
        );
        let proposition = Proposition::condition_is(condition, true);
        let conversions = crate::omt_census::conversion_count();
        let (key, work) = crate::instrumentation::measure_deterministic_work(|| {
            proposition_identity_key(&proposition)
        });
        assert!(key.is_some());
        assert_eq!(crate::omt_census::conversion_count(), conversions);
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

/// A fold whose endpoint reads a library value held in memory, a borrowed
/// Rust iterator's `len`, is alpha-equal to the same fold built again, as
/// `unfold` requires; the read is keyed by its state's identity, so the
/// work does not grow with the state's unrelated cells.
#[test]
fn algebraic_read_fold_alpha_keys_ignore_unrelated_cells() {
    use crate::kernel::{AlgebraicSchemas, AlgebraicType, SharedPureApplication};
    let algebraic_type = AlgebraicType {
        rigid: true,
        name: "SliceIter<uint8>".into(),
        arguments: vec![],
        variants: std::sync::Arc::new([]),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::new())),
    };
    let fold = |memory: &SharedMemory| {
        let read = AlgebraicTerm {
            algebraic_type: algebraic_type.clone(),
            node: AlgebraicTermNode::MemoryLoad {
                point: crate::kernel::ProgramPoint::at(&memory.clone()),
                pointer: Box::new(Address::new(
                    AddressBase::Heap(992_000),
                    AddressOffset::constant(0),
                )),
            },
        };
        let len = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
            "click::rust::slice_iter::len::<uint8>".into(),
            vec![PureFunctionArgument::algebraic(read)],
        ));
        SharedIntegerTerm::from(IntegerTerm::range_fold(
            int32_index(),
            IntegerTerm::constant_i64(0),
            Variable(324_000),
            Variable(324_001),
            IntegerTerm::Add(
                SharedIntegerTerm::from(IntegerTerm::Variable(Variable(324_000))),
                SharedIntegerTerm::from(len),
            ),
        ))
    };
    let mut work = Vec::new();
    for unrelated in [0u64, 8, 64, 512] {
        let mut memory = SymbolicMemory::new();
        for index in 0..unrelated {
            memory = memory.store(
                Address::new(
                    AddressBase::Heap(993_000 + index),
                    AddressOffset::constant(0),
                ),
                ProgramValue::Int32(retained_int32(int32_literal(0))),
            );
        }
        let memory = crate::kernel::intern_memory(memory);
        let (left, right) = (fold(&memory), fold(&memory));
        let (equal, measured) = crate::instrumentation::measure_deterministic_work(|| {
            integer_terms_alpha_equivalent(&left, &right)
        });
        assert_eq!(equal, Some(true));
        work.push(measured);
    }
    assert!(work.iter().all(|w| *w == work[0]), "{work:?}");
}

#[test]
fn alpha_machine_calls_share_repeated_arguments_and_keep_binder_ordinals() {
    use crate::kernel::{KernelFloatType, KernelType};
    use crate::kernel::{KernelTermExport, MachineOperandView};
    for floating in [false, true] {
        let mut samples = Vec::new();
        for depth in [8, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let binder = Variable(1_029_530);
            let mut root = if floating {
                KernelTerm::variable(KernelType::Program(ProgramType::Float32), binder)
            } else {
                int32_var(binder)
            };
            for _ in 0..depth {
                root = if floating {
                    KernelTerm::float_call(
                        KernelFloatType::Float32,
                        "shared_alpha".into(),
                        vec![(root.clone(), None), (root, None)],
                    )
                } else {
                    KernelTerm::machine_word_call(
                        MachineIntegerType::Int32,
                        "shared_alpha".into(),
                        vec![root.clone(), root],
                    )
                };
            }
            let mut bindings = fold_keys::bindings();
            bindings.bitvector.insert(binder, 5);
            let float_exports = KernelTermExport::float_export_count();
            let exports = KernelTermExport::machine_export_count();
            let (key, work) = crate::instrumentation::measure_deterministic_work(|| {
                alpha_machine_key::<false>(MachineOperandView::Shared(&root), &mut bindings, &mut 6)
                    .unwrap()
            });
            assert_eq!(key.root, depth);
            assert_eq!(key.nodes.len(), depth + 1);
            assert_eq!(
                key.nodes[0],
                AlphaMachineNode::Leaf(AlphaBitvectorKey::Variable(AlphaVariableKey::Bound(5)))
            );
            for (i, node) in key.nodes[1..].iter().enumerate() {
                if floating {
                    let edge = AlphaCallArgument::Scalar(ProgramType::Float32, i);
                    assert!(matches!(node, AlphaMachineNode::MixedCall(name, edges)
                    if name == "shared_alpha" && edges.as_slice() == [edge.clone(), edge]));
                } else {
                    assert!(
                        matches!(node, AlphaMachineNode::WordCall(name, edges) if name == "shared_alpha" && edges.as_slice() == [i, i])
                    );
                }
            }
            assert_eq!(KernelTermExport::float_export_count(), float_exports);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            samples.push(work);
        }
        assert!(samples.windows(2).all(|p| p[1] <= 5 * p[0]), "{samples:?}");
    }
}
