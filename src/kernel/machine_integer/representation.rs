//! The one map between a format and the term nodes that spell it today.
//!
//! The term arena records no width (`docs/internals/kernel.md`, "Important
//! types"): a 32- or 64-bit operation is a `Binary` node carrying its
//! format, and values of 8 and 16 bits ride in the 32-bit word as
//! their sign or zero extension. Rules ask this module for the node of an
//! operation, comparison or overflow test at a format, or for the format
//! and operation a node spells, and never match on a width themselves.
//!
//! Machine comparisons and overflow predicates carry their format, so both exist at
//! every format. Where a format has no operator node the answer is `None`,
//! and the rule is unavailable there: there are no 128-bit operators. That
//! is the representation gap `design/machine-integers.md` Stage 3 removes;
//! the test matrix names each one.

use super::{Operation, Relation};
use crate::kernel::MachineBinaryOp;
use crate::kernel::MachineIntegerType;
use crate::kernel::{BooleanOperandView, CompareRelation, MachineOperandView};

/// The word a format's values ride in, which decides its nodes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Word {
    /// 8 and 16 bits: a native value of its own width.
    Narrow,
    /// 32 bits: the 32-bit word.
    Bits32,
    /// `int64`.
    Signed64,
    /// `uint64`.
    Unsigned64,
    /// 128 bits: constants, variables, loads and casts only.
    Bits128,
}

fn word(ty: MachineIntegerType) -> Word {
    let format = ty.format();
    match (format.bits(), format.is_signed()) {
        (8 | 16, _) => Word::Narrow,
        (32, _) => Word::Bits32,
        (64, true) => Word::Signed64,
        (64, false) => Word::Unsigned64,
        _ => Word::Bits128,
    }
}

/// The width of the word whose arithmetic `ty`'s ring operations reduce
/// modulo: its own width for 8-, 16-, 32- and 64-bit formats, whose
/// operations are native nodes of that width, and `None` at 128 bits, which
/// has no operations.
pub(crate) fn word_bits(ty: MachineIntegerType) -> Option<u32> {
    match word(ty) {
        Word::Narrow => Some(ty.format().bits()),
        Word::Bits32 => Some(32),
        Word::Signed64 | Word::Unsigned64 => Some(64),
        Word::Bits128 => None,
    }
}

/// The format of the operator nodes a rule builds for `ty`'s ring
/// operations: `int32` for every format of at most 32 bits, whose
/// operations the rules read as 32-bit word operations (rule K1; a `uint32`
/// equality reads at both 32-bit formats until K6 goes), `ty` itself at 64
/// bits, and `None` at 128 bits, which has no operators. A `uint32`
/// operator of a program is its own node, which [`view_operation`] reads
/// as the same word operation.
pub(super) fn operator_format(ty: MachineIntegerType) -> Option<MachineIntegerType> {
    match word(ty) {
        Word::Bits32 => Some(MachineIntegerType::Int32),
        Word::Narrow | Word::Signed64 | Word::Unsigned64 => Some(ty),
        Word::Bits128 => None,
    }
}

/// Build the unsimplified operation over its two selected producers. The
/// 32-bit operators have signed syntax even for unsigned observations.
pub(crate) fn operation_observation(
    ty: MachineIntegerType,
    operation: Operation,
    left: &crate::kernel::SharedMachineIntegerTerm,
    right: &crate::kernel::SharedMachineIntegerTerm,
) -> Option<crate::kernel::IntegerTerm> {
    use crate::kernel::{IntegerTerm, KernelTerm, KernelTermNode, SharedMachineIntegerTerm};
    let format = operator_format(ty)?;
    let operand = |value: &SharedMachineIntegerTerm| {
        let term = value.producer_root();
        if format == MachineIntegerType::Int32
            && let KernelTermNode::MachineLiteral(literal) = term.node()
            && let (MachineIntegerType::UInt32, bits) = literal.written_bits()
        {
            use super::format_audit::{self, WordIdentity};
            format_audit::record(
                WordIdentity::UInt32ConstantPeeled,
                std::panic::Location::caller(),
            );
            return KernelTerm::int32_literal(bits as u32);
        }
        term.with_machine_observation_type(format)
    };
    let root = KernelTerm::machine_binary_shared_as(
        ty,
        format,
        machine_binary_op_of(operation),
        [operand(left), operand(right)],
    );
    Some(IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(
        ty, root,
    )?))
}

/// The operation and ordered operands of a machine addition, subtraction
/// or multiplication read at `ty`.
pub(crate) fn view_operation(
    ty: MachineIntegerType,
    value: crate::kernel::MachineOperandView<'_>,
) -> Option<(Operation, [crate::kernel::MachineOperandView<'_>; 2])> {
    let (format, op, arguments) = value.binary()?;
    if Some(format) != operator_format(ty)
        && !(ty.format().bits() == 32 && format == MachineIntegerType::UInt32)
    {
        return None;
    }
    Some((operation_of_machine_binary_op(op)?, arguments))
}

/// The format-carrying operator of a ring operation.
pub(in crate::kernel) fn machine_binary_op_of(operation: Operation) -> MachineBinaryOp {
    match operation {
        Operation::Add => MachineBinaryOp::Add,
        Operation::Subtract => MachineBinaryOp::Subtract,
        Operation::Multiply => MachineBinaryOp::Multiply,
    }
}

/// The ring operation a format-carrying operator is, if any.
fn operation_of_machine_binary_op(op: MachineBinaryOp) -> Option<Operation> {
    match op {
        MachineBinaryOp::Add => Some(Operation::Add),
        MachineBinaryOp::Subtract => Some(Operation::Subtract),
        MachineBinaryOp::Multiply => Some(Operation::Multiply),
        _ => None,
    }
}

/// Whether `value` is a machine `+`, `-` or `*` at any format.
pub(crate) fn is_ring_operation(value: crate::kernel::MachineOperandView<'_>) -> bool {
    [
        MachineIntegerType::Int32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ]
    .into_iter()
    .any(|ty| view_operation(ty, value).is_some())
}

/// The native comparison `left REL right` at `ty`, with the truth it is
/// filed at (`!=` is a false equality), built by the folding constructor
/// (`crate::kernel::StoredConditionTerm::machine_compare`). A narrow comparison is native at its
/// own format.
pub(crate) fn comparison(
    ty: MachineIntegerType,
    relation: Relation,
    operands: [MachineOperandView<'_>; 2],
) -> (crate::kernel::StoredConditionTerm, bool) {
    let compare = match relation {
        Relation::Less => CompareRelation::LessThan,
        Relation::LessEqual => CompareRelation::LessEqual,
        Relation::Equal | Relation::NotEqual => CompareRelation::Equal,
    };
    (
        crate::kernel::StoredConditionTerm::machine_compare(ty, compare, operands),
        relation != Relation::NotEqual,
    )
}

/// Whether an Integer comparison of exact observations of `ty` is spelled
/// as its native comparison. Every format has the native node
/// ([`comparison`]) and reads back from it; a 128-bit comparison keeps its
/// Integer form, because the kernel's order reasoning (the difference
/// graph, interval bounds) has no 128-bit nodes and decides it as Integers.
pub(crate) fn spells_comparison_natively(ty: MachineIntegerType) -> bool {
    word(ty) != Word::Bits128
}

/// Formats whose exact Integer observations can spell a machine comparison,
/// most specific first. Word equality has both signed and unsigned readings.
pub(crate) fn comparison_readings(
    format: MachineIntegerType,
    relation: CompareRelation,
) -> &'static [MachineIntegerType] {
    use MachineIntegerType as Ty;
    match (format, relation == CompareRelation::Equal) {
        (Ty::Int32, false) => &[Ty::Int32],
        (Ty::Int32 | Ty::UInt32, true) => &[Ty::Int32, Ty::UInt32],
        (Ty::UInt32, false) => &[Ty::UInt32],
        (Ty::Int64, false) => &[Ty::Int64],
        (Ty::Int64, true) => &[Ty::Int64, Ty::UInt64],
        (Ty::UInt64, false) => &[Ty::UInt64],
        (Ty::Int128, false) => &[Ty::Int128],
        (Ty::Int128, true) => &[Ty::Int128, Ty::UInt128],
        (Ty::UInt128, false) => &[Ty::UInt128],
        // A native narrow comparison reads its operands at its own format.
        (Ty::Int8, _) => &[Ty::Int8],
        (Ty::UInt8, _) => &[Ty::UInt8],
        (Ty::Int16, _) => &[Ty::Int16],
        (Ty::UInt16, _) => &[Ty::UInt16],
        _ => &[],
    }
}

/// Whether C arithmetic at `ty` can overflow its own range, so that its
/// overflow is undefined behavior a definedness fact is filed for: the
/// signed formats C computes at, `int32` and `int64`. Narrow operands are
/// promoted to `int` first, 128-bit values have no arithmetic, and unsigned
/// arithmetic wraps, which is defined (`design/machine-integers.md`,
/// "Decisions", 2026-10-24).
pub(crate) fn files_definedness(ty: MachineIntegerType) -> bool {
    matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::Int64)
}

/// The format, operation and operands of an overflow test of `+`, `-` or
/// `*`.
pub(crate) fn overflow_operation(
    condition: BooleanOperandView<'_>,
) -> Option<(MachineIntegerType, Operation, [MachineOperandView<'_>; 2])> {
    let (format, op, operands) = condition.overflow()?;
    let operation = Operation::from_overflow(op)?;
    Some((format, operation, operands))
}

/// A truncating quotient, floor right shift or remainder.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Division {
    /// `x / d`, truncated toward zero.
    Quotient,
    /// `x >> k`: the floor of `x / 2^k`, logical for an unsigned format and
    /// arithmetic for a signed one.
    ShiftRight,
    /// `x % d`, with the sign of `x`.
    Remainder,
}

/// The division, operand and divisor (or shift amount) of `value`, a word
/// read at `ty`. The operation's signedness is the format's: an unsigned
/// format's quotient is `Divide` at that format, as a signed one's is. Narrow
/// and 128-bit formats have none.
pub(crate) fn view_division(
    ty: MachineIntegerType,
    value: crate::kernel::MachineOperandView<'_>,
) -> Option<(Division, [crate::kernel::MachineOperandView<'_>; 2])> {
    use MachineIntegerType as Ty;
    let (format, op, args) = value.binary()?;
    if format != ty || !matches!(ty, Ty::Int32 | Ty::UInt32 | Ty::Int64 | Ty::UInt64) {
        return None;
    }
    let division = match op {
        MachineBinaryOp::Divide => Division::Quotient,
        MachineBinaryOp::ShiftRight => Division::ShiftRight,
        MachineBinaryOp::Remainder => Division::Remainder,
        _ => return None,
    };
    Some((division, args))
}

/// Whether `ty` is one of the 32- and 64-bit formats whose conversions
/// among themselves the legacy conversion nodes (`Int64From32`,
/// `UInt32From64`, ...) spell, as `conversion::convert_value`
/// builds them.
pub(crate) fn has_legacy_conversions(ty: MachineIntegerType) -> bool {
    matches!(word(ty), Word::Bits32 | Word::Signed64 | Word::Unsigned64) && ty.format().bits() >= 32
}

/// The mask and, for a signed format, the sign bit that spell an 8- or
/// 16-bit format's canonical carrier of a word's low bits (rule K7,
/// [`narrow_cast_word`]): `(2^w - 1, None)` unsigned, `(2^w - 1, Some(2^(w-1)))`
/// signed. `None` for a format of 32 bits or more.
pub(crate) fn narrow_carrier_mask(ty: MachineIntegerType) -> Option<(u32, Option<u32>)> {
    let format = ty.format();
    let bits = format.bits();
    if bits >= 32 {
        return None;
    }
    let mask = (1u32 << bits) - 1;
    Some((mask, format.is_signed().then_some(1u32 << (bits - 1))))
}

/// Rule K7' (`design/machine-integers.md`, Decisions, 2026-10-26, restated
/// 2026-10-30): the 32-bit word of the widening of `Cast(source ->
/// destination, value)` into an 8- or 16-bit format, from a source of at
/// most 64 bits. The cast is a value of its own width; its `int32` and
/// `uint32` widenings have this word. With `w` the operand's word (an 8- or
/// 16-bit operand's `int32` widening, a 32-bit `value` itself, a 64-bit
/// one's low word `UInt32From64(value)`),
/// `m = 2^bits - 1` and `s = 2^(bits - 1)`:
///
/// - unsigned destination: `w & m`;
/// - signed destination: `((w & m) ^ s) - s`.
///
/// Soundness: the cast denotes `n mod 2^bits` read in the destination, `n`
/// the operand's value, and its widening is the zero or sign extension of
/// those low bits. The operand's word, or
/// low word, is `n mod 2^32`, whose low `bits` bits are `n mod 2^bits`. The
/// mask zero-extends them; for `b` those bits, `(b ^ s) - s` is `b` when
/// `b < s` and `b - 2^bits` otherwise, with no 32-bit wrap, which is their
/// sign extension. `None` for any other conversion.
///
/// The e-graph interns this word from the operand's class
/// (`TermClasses::narrow_cast_node`); the matrix checks it value by value.
#[cfg(test)]
pub(crate) fn narrow_cast_word(
    source: MachineIntegerType,
    destination: MachineIntegerType,
    value: crate::kernel::KernelTerm,
) -> Option<crate::kernel::KernelTerm> {
    use crate::kernel::{
        KernelTerm, MachineBinaryOp as Op, MachineCastSpelling, MachineIntegerType as Ty,
        MachineOperandView as V,
        test_terms::{folded_subtract, int32_literal},
    };
    let (mask, sign) = narrow_carrier_mask(destination)?;
    let word = match source.format().bits() {
        8 | 16 => KernelTerm::machine_cast_folded(
            MachineCastSpelling::Generic,
            source,
            Ty::Int32,
            V::Shared(&value),
        ),
        32 => value,
        64 => KernelTerm::machine_cast_folded(
            MachineCastSpelling::UInt32From64,
            Ty::UInt64,
            Ty::UInt32,
            V::Shared(&value),
        ),
        _ => return None,
    };
    let operation = |op, left: &KernelTerm, bits| {
        KernelTerm::machine_binary_folded(
            Ty::Int32,
            op,
            [V::Shared(left), V::Shared(&int32_literal(bits))],
        )
    };
    let low = operation(Op::BitwiseAnd, &word, mask);
    Some(match sign {
        None => low,
        Some(sign) => folded_subtract(operation(Op::BitwiseXor, &low, sign), int32_literal(sign)),
    })
}

#[cfg(test)]
mod mixed_observation_tests {
    use super::*;
    use crate::kernel::*;

    fn opaque_root(ty: MachineIntegerType) -> KernelTerm {
        // The argument is a bare variable with no written width. A produced
        // Int32 slot would give the observation a different identity.
        let variable = WrittenWordSlot::rewritten_argument(test_terms::int32_variable(1007001))
            .expect("unsized variable");
        KernelTerm::written_word_call(ty, "mixed_observation_opaque".into(), [variable])
    }

    fn opaque(ty: MachineIntegerType) -> SharedMachineIntegerTerm {
        test_terms::selected_word_call(ty, &opaque_root(ty))
    }

    fn assert_opaque(child: MachineOperandView<'_>) {
        let (name, arguments) = child.word_call().expect("opaque word call");
        assert_eq!(name, "mixed_observation_opaque");
        assert_eq!(arguments.len(), 1);
        assert_eq!(
            arguments.get(0).unwrap().variable(),
            Some(&Variable(1007001))
        );
    }

    #[test]
    fn mixed_operations_preserve_native_formats_and_operand_order_without_export() {
        use crate::kernel::test_terms as t;
        use MachineBinaryOp as Op;
        use MachineIntegerType as T;
        let _session = VerificationSession::enter();
        for ty in [
            T::Int8,
            T::UInt8,
            T::Int16,
            T::UInt16,
            T::Int32,
            T::UInt32,
            T::Int64,
            T::UInt64,
        ] {
            let format = if ty == T::UInt32 { T::Int32 } else { ty };
            let opaque = opaque(ty);
            assert!(opaque.shared_operand().is_none());
            let sum = t::binary(
                ty,
                Op::Add,
                t::machine_variable(ty, Variable(1007003)),
                t::machine_variable(ty, Variable(1007004)),
            );
            for (literal, source) in [(true, t::machine_literal(ty, 3)), (false, sum)] {
                let shared = SharedMachineIntegerTerm::from_shared(ty, source).unwrap();
                for reverse in [false, true] {
                    let (left, right) = if reverse {
                        (&opaque, &shared)
                    } else {
                        (&shared, &opaque)
                    };
                    for (operation, op) in [
                        (Operation::Add, Op::Add),
                        (Operation::Subtract, Op::Subtract),
                        (Operation::Multiply, Op::Multiply),
                    ] {
                        let exports = KernelTermExport::machine_export_count();
                        let Some(IntegerTerm::Machine(result)) =
                            operation_observation(ty, operation, left, right)
                        else {
                            panic!("machine observation")
                        };
                        assert_eq!(result.ty(), ty);
                        let (actual, operator, children) = result.operand_view().binary().unwrap();
                        assert_eq!((actual, operator), (format, op));
                        let index = usize::from(reverse);
                        assert_opaque(children[1 - index]);
                        let child = children[index];
                        if literal {
                            assert_eq!(child.written_literal_bits(), Some((format, 3)));
                        } else {
                            let (written, add, [a, b]) = child.binary().unwrap();
                            assert_eq!((written, add), (ty, Op::Add));
                            assert_eq!(a.variable(), Some(&Variable(1007003)));
                            assert_eq!(b.variable(), Some(&Variable(1007004)));
                        }
                        assert!(result.shared_operand().is_some());
                        assert!(!result.has_boxed_operand());
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                    }
                }
            }
        }
        for ty in [T::Int128, T::UInt128] {
            let shared = SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1007005)),
            )
            .unwrap();
            let root = opaque_root(ty);
            assert!(SharedMachineIntegerTerm::from_selected_word_call(ty, &root).is_none());
            let call = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
            assert_opaque(call.operand_view());
            let exports = KernelTermExport::machine_export_count();
            for op in Operation::ALL {
                assert!(operation_observation(ty, op, &shared, &call).is_none());
                assert!(operation_observation(ty, op, &call, &shared).is_none());
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn two_opaque_operands_keep_the_unsigned_observation_and_signed_operator() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt32;
        let operand = opaque(ty);
        assert!(operand.shared_operand().is_none());
        let exports = KernelTermExport::machine_export_count();
        let producer = operand.producer();
        assert!(producer.node().written_word_slots().is_some());
        assert_opaque(operand.operand_view());
        assert!(!producer.node().written_call_has_native_output());
        let Some(IntegerTerm::Machine(result)) =
            operation_observation(ty, Operation::Subtract, &operand, &operand)
        else {
            panic!("a retained subtraction")
        };
        assert_eq!(result.ty(), ty);
        let (format, op, children) = result.operand_view().binary().unwrap();
        assert_eq!(
            (format, op),
            (MachineIntegerType::Int32, MachineBinaryOp::Subtract)
        );
        for child in children {
            assert_opaque(child);
        }
        assert!(std::ptr::eq(producer, operand.producer()));
        assert!(!producer.node().written_call_has_native_output());
        assert!(!result.has_boxed_operand());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_and_written_casts_borrow_the_opaque_call_without_output() {
        use MachineIntegerType as T;
        let _session = VerificationSession::enter();
        let call = opaque(T::Int32);
        let exports = KernelTermExport::machine_export_count();
        for (to, spelling) in [
            (T::Int16, MachineCastSpelling::Generic),
            (T::Int64, MachineCastSpelling::Int64From32),
            (T::UInt64, MachineCastSpelling::UInt64FromInt32),
        ] {
            for converted in [call.cast_operand(to), call.checking_cast_operand(to)] {
                let KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } = converted.producer().node()
                else {
                    panic!("a symbolic conversion")
                };
                assert_eq!((*encoding, *source, *destination), (spelling, T::Int32, to));
                assert_eq!(operand, call.producer());
                assert_opaque(MachineOperandView::Shared(operand));
                assert!(!operand.node().written_call_has_native_output());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn mixed_operation_readings_still_require_each_exact_range_premise() {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1007010));
        let shared = SharedMachineIntegerTerm::from_shared(
            ty,
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [x.clone(), x]),
        )
        .unwrap();
        let call = opaque(ty);
        let sum =
            test_terms::int32_add(call.producer().clone(), test_terms::int32_variable(1007011));
        let compound = SharedMachineIntegerTerm::observe_shared(ty, sum).unwrap();
        for operand in [call, compound] {
            let exact = Operation::Add.exact(
                IntegerTerm::Machine(shared.clone()),
                IntegerTerm::Machine(operand),
            );
            let exports = KernelTermExport::machine_export_count();
            use super::super::identity;
            let exact_root = exact.clone().into();
            let (observed, bounds) =
                identity::machine_operation_of_integer_value_shared(&exact_root, ty).unwrap();
            assert_eq!(bounds.len(), 2);
            let (format, reading) = identity::mathematical_shared(&observed).unwrap();
            assert_eq!(format, ty);
            assert!(identity::same_exact_value_shared(
                &reading.into(),
                &exact_root
            ));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let goal = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessThan
                    .condition(exact, IntegerTerm::constant_i64(0)),
                true,
            );
            let premises: Vec<_> = bounds
                .iter()
                .map(|b| b.stating_facts()[0].clone())
                .collect();
            let missing = crate::kernel::proof::PureFactStore::default();
            let lower = missing.clone().with_fact(premises[0].clone());
            let upper = missing.clone().with_fact(premises[1].clone());
            let full = lower.clone().with_fact(premises[1].clone());
            let exports = KernelTermExport::machine_export_count();
            assert!(missing.shared_operation_reading(&goal).is_none());
            assert!(lower.shared_operation_reading(&goal).is_none());
            assert!(upper.shared_operation_reading(&goal).is_none());
            assert!(full.shared_operation_reading(&goal).is_some());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/machine_integer/representation.rs");
    }
}
