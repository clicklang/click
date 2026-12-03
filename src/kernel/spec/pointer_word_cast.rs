//! Preserve an explicit pointer cast's selected read and recover the complete
//! word when checking the resulting pointer.

use super::*;

thread_local! {
    static KEEP_WRITTEN_READ: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(in crate::kernel) struct PointerWordCastScope(bool);

impl PointerWordCastScope {
    pub(super) fn enter(expression: &SpecExpression, target: ProgramType) -> Self {
        // This boundary covers one complete read optionally cleared with a
        // written mask. Other cast operands keep their existing producers.
        let read = |expression: &SpecExpression| {
            matches!(
                expression,
                SpecExpression::MemoryLoad {
                    value_type: ProgramType::UInt64 | ProgramType::Int64,
                    ..
                }
            )
        };
        let literal = |expression: &SpecExpression| {
            let expression = match expression {
                SpecExpression::BitwiseNot(operand) => operand,
                expression => expression,
            };
            matches!(expression, SpecExpression::Value(value)
                if value.value().written_machine().is_some_and(|(_, word)| word.written_leaf().is_some_and(|leaf|
                    matches!(leaf, crate::kernel::WrittenMachineLeaf::Literal(..)))))
        };
        let keep = target.is_object_pointer()
            && (read(expression)
                || matches!(expression, SpecExpression::BitwiseAnd(left, right)
                    if (read(left) && literal(right)) || (read(right) && literal(left))));
        Self(KEEP_WRITTEN_READ.replace(keep))
    }

    pub(in crate::kernel) fn keeps_written_read() -> bool {
        KEEP_WRITTEN_READ.get()
    }
}

impl Drop for PointerWordCastScope {
    fn drop(&mut self) {
        KEEP_WRITTEN_READ.set(self.0);
    }
}

pub(in crate::kernel) fn checked_value(
    cast: &Pointer,
    assumptions: &PureFactContext,
) -> Option<Pointer> {
    // The opaque bounds owner identifies the complete written read. A member
    // selection or other pointer conversion may have supplied different bounds.
    if cast.bounds_are_known() || cast.bounds_owner() != Some(cast.provenance()) {
        return None;
    }
    let origin = cast.provenance().as_loaded_value()?;
    let bits = MachineOperandView::from(cast.address().integer_address_bits()?);
    let (read, mask) = match bits.binary() {
        Some((
            format @ (MachineIntegerType::Int64 | MachineIntegerType::UInt64),
            MachineBinaryOp::BitwiseAnd,
            [left, right],
        )) => {
            if let Some(mask) = right.literal() {
                (left, Some((format, mask, false)))
            } else {
                (right, Some((format, left.literal()?, true)))
            }
        }
        None => (bits, None),
        _ => return None,
    };
    let (point, cell, kind) = read.written_read_point()?;
    if cell != origin.defining_address || Some(kind) != LoadKind::of_type(ProgramType::UInt64) {
        return None;
    }
    let ExecutionValue::Native(value @ ProgramValue::PointerInteger(_)) =
        crate::kernel::memory_history::complete_pointer_carrier_read_at(point, &cell, assumptions)?
    else {
        return None;
    };
    let mut obligations = Vec::new();
    let value = if let Some((format, mask, reversed)) = mask {
        let mask = format.value_from_term(mask);
        let (left, right) = if reversed {
            (mask, value)
        } else {
            (value, mask)
        };
        let mut paths = crate::kernel::eval::apply_program_bitwise_binary(
            left,
            right,
            ExecutionFacts::new(),
            Vec::new(),
            assumptions,
            BitwiseOperation::And,
        );
        if paths.len() != 1 {
            return None;
        }
        let path = paths.pop()?;
        obligations = path.obligations;
        let ExpressionOutcome::Value(value @ ProgramValue::PointerInteger(_)) = path.outcome else {
            return None;
        };
        value
    } else {
        value
    };
    let value = apply_spec_cast(
        value,
        cast.program_type(),
        ExecutionFacts::new(),
        obligations,
        assumptions,
    )
    .pop()?;
    if !value.obligations.is_empty() {
        return None;
    }
    let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = value.outcome else {
        return None;
    };
    Some(pointer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_pointer_word_cast_keeps_the_selected_cell_and_recovers_its_complete_pointer() {
        let _session = crate::kernel::VerificationSession::enter();
        let written = Address::symbolic(Variable(1_099_733));
        let selected = Address::symbolic(Variable(1_099_734));
        let target = Address::symbolic(Variable(1_099_735));
        let pointee = ProgramType::UInt64Pointer;
        let pointer = Pointer::new(target.clone(), pointee)
            .with_bounds(Some(SubobjectBounds::constant(target, 24)));
        let bits = OldMachineTerm::integer_address(pointer.address().clone());
        let word = ProgramValue::UInt64(bits.clone());
        let complete = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(word.clone()),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        });
        let observe = |memory: &SymbolicMemory| {
            let point = ProgramPoint::of_memory(memory);
            let word_kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
            let bits = OldMachineTerm::read_named(point.clone(), selected.clone(), word_kind);
            let cast = Pointer::from_read_at(
                Address::from_integer_address(bits),
                pointee,
                point.shared_memory(),
                &point,
                &selected,
            );
            let (read_point, cell, kind) =
                MachineOperandView::from(cast.integer_cast_word().unwrap())
                    .written_read_point()
                    .unwrap();
            assert_eq!(read_point.shared_memory(), point.shared_memory());
            assert_eq!(cell, selected);
            assert_eq!(kind, word_kind);
            cast
        };
        let before = SymbolicMemory::new();
        let stored = before.clone().store(written.clone(), complete);
        let cast = observe(&stored);
        let empty = PureFactContext::new();
        assert!(checked_value(&cast, &empty).is_none());
        let known = empty.assume_proposition(Proposition::condition_is(
            StoredConditionTerm::address_equal(&written, &selected),
            true,
        ));
        let recovered = checked_value(&cast, &known).expect("the complete selected word");
        assert_eq!(recovered.address(), pointer.address());
        assert_eq!(recovered.provenance(), pointer.provenance());
        assert_eq!(recovered.bounds(), pointer.bounds());
        let only_bits = before.store(written.clone(), word);
        assert!(checked_value(&observe(&only_bits), &known).is_none());
        let partial = stored.store(
            written.offset_by_bytes(4),
            ProgramValue::UInt32(0u32.into()),
        );
        assert!(checked_value(&observe(&partial), &known).is_none());
        assert_eq!(checked_value(&cast, &known), Some(pointer));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/pointer_word_cast.rs");
}
