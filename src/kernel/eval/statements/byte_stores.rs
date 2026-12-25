//! Representation facts established by one checked unsigned byte assignment.
//! The source of a fragment is a load or a private temporary, never a
//! numerically equal value. The selected range also frames the untouched
//! bytes on either side, including when the assignment discards a fragment.

use super::*;
use crate::kernel::{AlgebraicType, KernelTerm, MachineBinaryOp, StoredAlgebraicTerm};

fn byte_array(point: &ProgramPoint, base: &Pointer) -> KernelTerm {
    let point = crate::kernel::spec::array_ref_read_point(point, &base.address().base);
    KernelTerm::shared_array_reference(
        Some(point),
        KernelTerm::shared_pointer_value(base.shared().clone()),
        ProgramType::UInt8,
    )
    .expect("byte array reference")
}

fn snapshot(array: &KernelTerm, lo: &KernelTerm, hi: &KernelTerm) -> StoredAlgebraicTerm {
    let value = KernelTerm::algebraic_call(
        AlgebraicType::representation(),
        crate::kernel::REPRESENTATION_FUNCTION_NAME.into(),
        vec![
            (array.clone(), None),
            (lo.clone(), None),
            (hi.clone(), None),
        ],
    );
    StoredAlgebraicTerm::from_root(value).expect("representation is algebraic")
}

fn next(index: &KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_shared(
        MachineIntegerType::UInt64,
        MachineBinaryOp::Add,
        [index.clone(), super::super::operators::uint64_literal(1)],
    )
}

fn load(state: &ExecutionState, value: &ProgramExpression) -> Option<StoredAlgebraicTerm> {
    if let ProgramExpression::Variable(name) = value {
        return state
            .locals
            .byte_origins
            .get(&state.locals.resolve_binding(name))
            .cloned();
    }
    let (base, _, index) = expression::byte_access(state, value, IndexedAccess::Read)?;
    Some(snapshot(
        &byte_array(&state.program_point(), base),
        &index,
        &next(&index),
    ))
}

pub(super) fn record(
    before: &ExecutionState,
    target: &ProgramExpression,
    source: &ProgramExpression,
    successors: &mut [StatementExecutionPath],
) {
    let origin = load(before, source);
    for successor in successors {
        let StatementOutcome::Normal(state) = &mut successor.outcome else {
            continue;
        };
        if let ProgramExpression::Variable(name) = target {
            let name = state.locals.resolve_binding(name);
            if let Some(origin) = &origin
                && let Some(slot) = state.locals.slot(&name)
                && crate::kernel::block_is_never_address_taken_local(&slot.base)
            {
                state.locals.byte_origins.insert(name, origin.clone());
            }
            continue;
        }
        let Some((base, range, index)) =
            expression::byte_access(before, target, IndexedAccess::WrittenStore)
        else {
            continue;
        };
        let from = byte_array(&before.program_point(), base);
        let to = byte_array(&state.program_point(), base);
        let after_byte = next(&index);
        let bound =
            |value| KernelTerm::written_machine_operand_view(MachineIntegerType::UInt64, value);
        let (lo, hi) = range.retained_bounds();
        let start = bound(lo.operand_view());
        let end = bound(hi.operand_view());
        let mut establish = |left, right| {
            successor
                .facts
                .push(ExecutionPureFact::certified(Proposition::Equal(
                    Term::Algebraic(left),
                    Term::Algebraic(right),
                )));
        };
        for (lo, hi) in [(&start, &index), (&after_byte, &end)] {
            establish(snapshot(&to, lo, hi), snapshot(&from, lo, hi));
        }
        if let Some(fragment) = &origin {
            establish(snapshot(&to, &index, &after_byte), fragment.clone());
        }
    }
}
