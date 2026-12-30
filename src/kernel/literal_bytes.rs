//! Typed byte clauses shared by call planning and checking. Planning can
//! pair two clauses to choose a length. An explicit step checks each clause
//! independently at the given length, without looking for another witness.
use super::prelude::*;
use super::{IntegerComparisonOperator, IntegerNode, MachineIntegerConstant, MachineIntegerType};

pub(super) struct ByteClause<'a> {
    pub pointer: &'a BindingName,
    pub length: &'a BindingName,
    pub test: ByteTest,
}

pub(super) enum ByteTest {
    At(u8),
    ExcludedBefore(MachineIntegerType, u8),
    DefinedThrough(MachineIntegerType),
}

fn binding(expr: &SpecExpression) -> Option<&BindingName> {
    match expr {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => Some(name),
        _ => None,
    }
}

fn value(expr: &SpecExpression) -> Option<&ExecutionValue> {
    match expr {
        SpecExpression::Value(value)
        | SpecExpression::ProgramExpression(ProgramExpression::Value(value)) => Some(value.value()),
        _ => None,
    }
}

fn literal(value: &ExecutionValue) -> Option<MachineIntegerConstant> {
    let (format, operand) = value.written_machine()?;
    operand.written_literal()?.constant_at(format)
}

fn byte(expr: &SpecExpression) -> Option<u8> {
    u8::try_from(literal(value(expr)?)?.to_u128()?).ok()
}

fn byte_load(load: &SpecExpression) -> Option<(&BindingName, &SpecExpression)> {
    let SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        value_type: ProgramType::UInt8,
        pointer,
        exact: false,
    } = load
    else {
        return None;
    };
    let SpecExpression::PointerOffset {
        pointer,
        elements,
        byte_width: 1,
    } = pointer.as_ref()
    else {
        return None;
    };
    Some((binding(pointer)?, elements))
}

fn byte_test(
    fact: &SpecProposition,
    expected: ComparisonOperator,
) -> Option<(&BindingName, &SpecExpression, u8)> {
    let SpecProposition::Comparison {
        left,
        operator,
        right,
    } = fact
    else {
        return None;
    };
    if *operator != expected {
        return None;
    }
    let (load, marker) = if let Some(marker) = byte(right) {
        (left, marker)
    } else {
        (right, byte(left)?)
    };
    let (pointer, index) = byte_load(load)?;
    Some((pointer, index, marker))
}

pub(super) fn byte_clause(fact: &SpecProposition) -> Option<ByteClause<'_>> {
    use SpecProposition::*;
    if let Some((pointer, index, marker)) = byte_test(fact, ComparisonOperator::Equal) {
        return Some(ByteClause {
            pointer,
            length: binding(index)?,
            test: ByteTest::At(marker),
        });
    }
    let (variable, format, body) = match fact {
        ForAllMachineInteger {
            variable,
            integer_type,
            body,
            ..
        } => (variable, *integer_type, body),
        ForAllInt32 { variable, body, .. } => (variable, MachineIntegerType::Int32, body),
        _ => return None,
    };
    let Implies(guard, conclusion) = body.as_ref() else {
        return None;
    };
    let bound = |expr: &SpecExpression| {
        value(expr)
            .and_then(ExecutionValue::written_machine)
            .is_some_and(|(ty, operand)| ty == format && operand.variable() == Some(variable))
    };
    let upper = match guard.as_ref() {
        And(lower, upper) => {
            let Comparison {
                left,
                operator: ComparisonOperator::LessEqual,
                right,
            } = lower.as_ref()
            else {
                return None;
            };
            if byte(left) != Some(0) || !bound(right) {
                return None;
            }
            upper.as_ref()
        }
        upper if !format.is_signed() => upper,
        _ => return None,
    };
    match upper {
        Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right,
        } if bound(left) => {
            let (pointer, index, marker) = byte_test(conclusion, ComparisonOperator::NotEqual)?;
            let length = binding(right)?;
            bound(index).then_some(ByteClause {
                pointer,
                length,
                test: ByteTest::ExcludedBefore(format, marker),
            })
        }
        IntegerComparison {
            left: SpecIntegerExpression::Term(left),
            operator: IntegerComparisonOperator::LessThan,
            right: SpecIntegerExpression::FromMachine(right),
        } if !format.is_signed() => {
            let IntegerNode::Machine(k) = left.node() else {
                return None;
            };
            if k.ty() != format || k.operand_view().variable() != Some(variable) {
                return None;
            }
            let SpecExpression::Add(length, one) = right.as_ref() else {
                return None;
            };
            let one = literal(value(one)?)?;
            let OperationDefined(load) = conclusion.as_ref() else {
                return None;
            };
            let (pointer, index) = byte_load(load)?;
            let length = binding(length)?;
            (one.format() == format && one.bits() == 1 && bound(index)).then_some(ByteClause {
                pointer,
                length,
                test: ByteTest::DefinedThrough(format),
            })
        }
        _ => None,
    }
}

/// Number of bytes before the marker or the end of the selected slice.
/// An interrupted scan proves nothing, even when no marker was seen.
pub(super) fn non_marker_prefix(bytes: &[u8], marker: u8) -> Option<usize> {
    for (index, &byte) in bytes.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        if index.is_multiple_of(256)
            && crate::instrumentation::exceeded_verification_limit_context().is_some()
        {
            return None;
        }
        if byte == marker {
            return Some(index);
        }
    }
    Some(bytes.len())
}

/// A concrete check proves just this clause. Storage coverage, separation
/// and every other clause remain the responsibility of the view operation.
pub(super) fn check(state: &ExecutionState, fact: &SpecProposition) -> Option<bool> {
    crate::instrumentation::record_deterministic_work(1);
    if let SpecProposition::Comparison {
        left,
        operator: ComparisonOperator::LessThan,
        right,
    } = fact
    {
        let length = literal(state.locals.get(binding(left)?)?)?;
        let bound = literal(value(right)?)?;
        return (length.format() == bound.format() && !length.format().is_signed())
            .then(|| length.bits() < bound.bits());
    }
    let ByteClause {
        pointer,
        length,
        test,
    } = byte_clause(fact)?;
    let length = literal(state.locals.get(length)?)?;
    let n = usize::try_from(length.to_u128()?).ok()?;
    let pointer = state
        .locals
        .nonvolatile_scalar(pointer, ProgramType::UInt8.ptr())?;
    let address = pointer.shared_pointer()?.node().address.written().ok()?;
    let AddressBase::StringLiteral { bytes, .. } = &address.base else {
        return None;
    };
    let offset = usize::try_from(address.offset.as_const()?).ok()?;
    let bytes = bytes.get(offset..)?;
    match test {
        ByteTest::At(marker) => Some(*bytes.get(n)? == marker),
        ByteTest::ExcludedBefore(format, marker) if format == length.format() => {
            Some(non_marker_prefix(bytes.get(..n)?, marker)? == n)
        }
        // All literal bytes are initialized. The written addition must
        // fit its machine type before conversion to a mathematical integer.
        ByteTest::DefinedThrough(format) if format == length.format() => {
            let end = n.checked_add(1)?;
            MachineIntegerConstant::from_unsigned(format, end as u128)?;
            Some(end <= bytes.len())
        }
        _ => None,
    }
}
