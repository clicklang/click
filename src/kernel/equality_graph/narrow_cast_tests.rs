//! Rule K7' in the e-graph: a conversion into an 8- or 16-bit format is a
//! value of its own width, whose 32-bit widening at its operand's word's
//! format is in the class of the masked word, `w & m` or `((w & m) ^ s) - s`
//! (`machine_integer::representation::narrow_cast_word`), with no fact. Its
//! widening at the other 32-bit format is σ of that word.

use super::*;
use crate::kernel::MachineIntegerType as Ty;
use crate::kernel::VerificationSession;
use crate::kernel::machine_integer::representation::narrow_carrier_mask;
use crate::kernel::test_terms::{folded_subtract, int32_literal, machine_variable, uint32_literal};
use crate::kernel::{MachineBinaryOp as Op, MachineCastSpelling, MachineOperandView as V};

fn var(format: Ty, id: u64) -> KernelTerm {
    machine_variable(format, Variable(id))
}

/// The integral conversion `machine_integer_cast` builds.
fn cast(source: Ty, destination: Ty, value: KernelTerm) -> KernelTerm {
    value
        .with_machine_observation_type(source)
        .checking_machine_cast(source, destination)
}

/// The 32-bit low word of a 64-bit value (`uint32_from_64`).
fn low_word(value: &KernelTerm) -> KernelTerm {
    KernelTerm::machine_cast_folded(
        MachineCastSpelling::UInt32From64,
        Ty::UInt64,
        Ty::UInt32,
        V::Shared(value),
    )
}

/// `left op right` at `int32`, folded as `machine_binary` folds it.
fn int32_op(op: Op, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_folded(Ty::Int32, op, [V::Shared(&left), V::Shared(&right)])
}

/// Rule K7''s word of a conversion of `value` from `source` into the narrow
/// `destination`: `w & m`, or `((w & m) ^ s) - s` for a signed destination,
/// of the operand's 32-bit word `w` (the word `narrow_cast_word` builds).
fn narrow_cast_word(source: Ty, destination: Ty, value: KernelTerm) -> Option<KernelTerm> {
    let (mask, sign) = narrow_carrier_mask(destination)?;
    let word = match source.format().bits() {
        8 | 16 => cast(source, Ty::Int32, value),
        32 => value,
        64 => low_word(&value),
        _ => return None,
    };
    let low = int32_op(Op::BitwiseAnd, word, int32_literal(mask));
    Some(match sign {
        None => low,
        Some(sign) => folded_subtract(
            int32_op(Op::BitwiseXor, low, int32_literal(sign)),
            int32_literal(sign),
        ),
    })
}

/// The `int32` and `uint32` widenings of the narrow `value` of `format`.
fn widenings(format: Ty, value: &KernelTerm) -> [KernelTerm; 2] {
    [Ty::Int32, Ty::UInt32].map(|to| cast(format, to, value.clone()))
}

const NARROW: [Ty; 4] = [Ty::Int8, Ty::UInt8, Ty::Int16, Ty::UInt16];
const SOURCES: [Ty; 8] = [
    Ty::Int8,
    Ty::UInt8,
    Ty::Int16,
    Ty::UInt16,
    Ty::Int32,
    Ty::UInt32,
    Ty::Int64,
    Ty::UInt64,
];

#[test]
fn a_narrow_cast_is_its_word_with_no_fact() {
    let _session = VerificationSession::enter();
    for destination in NARROW {
        for source in SOURCES {
            if source == destination {
                continue;
            }
            let x = var(source, 173_001);
            let cast = cast(source, destination, x.clone());
            let word = narrow_cast_word(source, destination, x.clone()).unwrap();
            // The word is `int32` for an `int32` or narrow operand, `uint32`
            // for a `uint32` operand or a 64-bit one's low word.
            let word_format = if source.format().bits() < 32 || source == Ty::Int32 {
                Ty::Int32
            } else {
                Ty::UInt32
            };
            let graph = EqualityGraph::default();
            for (to, widened) in [Ty::Int32, Ty::UInt32]
                .into_iter()
                .zip(widenings(destination, &cast))
            {
                let expected = if to == word_format {
                    word.clone()
                } else {
                    self::cast(word_format, to, word.clone())
                };
                assert!(
                    graph.are_int32_equal(&widened, &expected),
                    "{source:?} -> {destination:?}: {widened:?} == {expected:?}"
                );
                // Another width's mask is not the cast's word.
                let other = if destination.format().bits() == 8 {
                    Ty::UInt16
                } else {
                    Ty::UInt8
                };
                let wrong = narrow_cast_word(source, other, x.clone()).unwrap();
                assert!(
                    !graph.are_int32_equal(&widened, &wrong),
                    "{source:?} -> {destination:?}"
                );
                // Nor is the operand's own word, unless the cast keeps the
                // operand's value.
                if destination.format().contains(source.format()) {
                    continue;
                }
                let operand_word = if source.format().bits() < 32 {
                    self::cast(source, Ty::Int32, x.clone())
                } else if source.format().bits() == 64 {
                    low_word(&x)
                } else {
                    x.clone()
                };
                assert!(
                    !graph.are_int32_equal(&widened, &operand_word),
                    "{source:?} -> {destination:?}"
                );
            }
        }
    }
}

/// The source's spelling meets the cast through its operand's class: an
/// equality learned of the operand reaches the written mask of the other.
#[test]
fn a_narrow_cast_meets_the_mask_of_an_equal_operand() {
    let _session = VerificationSession::enter();
    let (x, y) = (var(Ty::Int32, 173_011), var(Ty::Int32, 173_012));
    let cast = cast(Ty::UInt32, Ty::UInt8, x.clone());
    let [_, widened] = widenings(Ty::UInt8, &cast);
    let mask = int32_op(Op::BitwiseAnd, y.clone(), uint32_literal(255));
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_int32_equal(&widened, &mask));
    graph.add_int32_equality(&x, &y);
    assert!(graph.are_int32_equal(&widened, &mask));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/narrow_cast_tests.rs");
}
