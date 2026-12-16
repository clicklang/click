use super::*;
use crate::kernel::{
    KernelTerm, KernelTermExport, MachineBinaryOp, MachineCastSpelling, VerificationSession,
};

use crate::kernel::test_terms::{self as terms, machine_binary as binary};
fn reads() -> [KernelTerm; 3] {
    let pointer = Address::new("retained-retained_state".into(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new()
        .with_block(pointer.base.clone(), 64)
        .store(pointer.clone(), ProgramValue::int32_literal(2));
    let other = pointer.with_offset(AddressOffset::constant(32));
    let separate = memory.clone().store(other, ProgramValue::int32_literal(3));
    let overlap = memory
        .clone()
        .store(pointer.clone(), ProgramValue::int32_literal(3));
    [memory, separate, overlap].map(|memory| {
        terms::machine_read(
            MachineIntegerType::Int32,
            ProgramPoint::unplaced(&(crate::kernel::intern_memory(memory))),
            pointer.clone(),
            LoadKind::Int32,
        )
    })
}
fn assert_source_cells_cold(read: &KernelTerm) {
    let (point, _, _) = MachineOperandView::Shared(read)
        .written_read_parts()
        .unwrap();
    let source = point.seen_memory();
    let cells = source.memory().cells.concrete();
    assert!(!cells.is_empty());
    for (_, value) in cells.iter() {
        let root = value.value().shared().expect("retained cell");
        assert!(!root.has_boxed_machine_output());
    }
}

fn scaled(root: &KernelTerm) -> AddressOffset {
    AddressOffset::int32_scaled(
        MachineOperandView::Shared(root).retain(MachineIntegerType::Int32),
        4,
    )
}

#[test]
fn state_indices_preserve_operand_syntax_and_frame_limits() {
    let _session = VerificationSession::enter();
    let context = PureFactContext::new();
    let [before, separate, overlap] = reads();
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
    ] {
        for op in [
            MachineBinaryOp::Add,
            MachineBinaryOp::Subtract,
            MachineBinaryOp::Multiply,
            MachineBinaryOp::BitwiseAnd,
        ] {
            let left = binary(format, op, before.clone(), terms::int32_literal(1));
            for (read, allowed) in [
                (&before, true),
                (
                    &separate,
                    format.format().bits() == 32 && op != MachineBinaryOp::BitwiseAnd,
                ),
                (&overlap, false),
            ] {
                let right = binary(format, op, read.clone(), terms::int32_literal(1));
                let a = left.with_machine_observation_type(MachineIntegerType::Int32);
                let b = right.with_machine_observation_type(MachineIntegerType::Int32);
                let exports = KernelTermExport::machine_export_count();
                for (a, b) in [(&left, &right), (&a, &b), (&a, &right), (&left, &b)] {
                    assert_eq!(
                        context.operands_state_equivalent(a.into(), b.into()),
                        allowed,
                        "{format:?} {op:?}"
                    );
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
    for read in [&before, &separate, &overlap] {
        assert_source_cells_cold(read);
    }
    let cast = |value| {
        terms::machine_cast_spelled(
            MachineCastSpelling::Int64From32,
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            value,
        )
    };
    for (a, b, expected) in [
        (cast(before.clone()), cast(before.clone()), true),
        (cast(before.clone()), cast(separate.clone()), false),
        (terms::int32_literal(1), terms::uint32_literal(1), false),
        (terms::int32_variable(994100), before, false),
    ] {
        assert_eq!(
            context.operands_state_equivalent((&a).into(), (&b).into()),
            expected
        );
        assert_eq!(
            context.operands_state_equivalent(
                MachineOperandView::Shared(
                    &a.with_machine_observation_type(MachineIntegerType::Int32)
                ),
                MachineOperandView::Shared(
                    &b.with_machine_observation_type(MachineIntegerType::Int32)
                )
            ),
            expected
        );
    }
}

#[test]
fn state_source_index_matches_retained_signed_and_unsigned_ring_terms() {
    let _session = VerificationSession::enter();
    let [before, separate, overlap] = reads();
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        let offsets = [before.clone(), separate.clone(), overlap.clone()].map(|read| {
            let native = binary(format, MachineBinaryOp::Add, read, terms::int32_literal(1));
            let root = native.with_machine_observation_type(MachineIntegerType::Int32);
            assert_eq!(
                operand_fingerprint(
                    MachineOperandView::Shared(&native),
                    OperandFingerprintPolicy::MemoryState(true)
                ),
                operand_fingerprint(
                    MachineOperandView::Shared(&root),
                    OperandFingerprintPolicy::MemoryState(true)
                ),
            );
            scaled(&root)
        });
        let [source, target, changed] = offsets;
        assert_eq!(offset_state_shape(&source), offset_state_shape(&target));
        let end = AddressOffset::constant(12);
        let fact = Proposition::condition_is(
            StoredConditionTerm::address_offset_equal(&source.clone(), &end.clone()),
            true,
        );
        let parent = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let context = parent.clone().assume_proposition(fact.clone());
        // Registration follows the exact source cell to collect its dependencies.
        // Both registration and subsequent lookups leave that cell unprojected.
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_source_cells_cold(&before);
        assert!(context.has_pointer_offset_state_fact(&target, &end.clone()));
        assert!(context.has_pointer_offset_state_fact(&end.clone(), &target));
        assert!(!context.has_pointer_offset_state_fact(&changed, &end.clone()));
        assert!(!parent.has_pointer_offset_state_fact(&target, &end.clone()));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for read in [&before, &separate, &overlap] {
            assert_source_cells_cold(read);
        }
    }
}

#[test]
fn cached_state_syntax_never_caches_context_authority() {
    let _session = VerificationSession::enter();
    let memory =
        crate::kernel::intern_memory(SymbolicMemory::new().with_block("retained_state-alias", 16));
    let pointers = [994110, 994111].map(|id| {
        Address::new(
            "retained_state-alias".into(),
            AddressOffset::variable(Variable(id)),
        )
    });
    let roots = pointers.each_ref().map(|pointer| {
        terms::machine_read(
            MachineIntegerType::Int32,
            ProgramPoint::unplaced(&memory),
            pointer.clone(),
            LoadKind::Int32,
        )
    });
    let fact = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(
            &pointers[0].offset.clone(),
            &pointers[1].offset.clone(),
        ),
        true,
    );
    let parent = PureFactContext::new();
    let child = parent.clone().assume_proposition(fact.clone());
    for (context, expected) in [(&child, true), (&parent, false), (&child, true)] {
        assert_eq!(
            context.operands_state_equivalent(
                MachineOperandView::Shared(&roots[0]),
                MachineOperandView::Shared(&roots[1])
            ),
            expected
        );
    }
}

mod scaling_tests {
    use super::*;
    include!(
        "../../../scaling_tests/kernel/assumptions/proposition_reasoning/retained_memory_indices.rs"
    );
}
