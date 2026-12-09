//! Machine operators built over operand roots with the folds of the
//! `OldMachineTerm` smart constructors (`OldMachineTerm::machine_binary`,
//! `machine_unary` and the casts), so a caller that holds roots builds the
//! same term without an old-tree round trip.

use super::*;

/// The root of a 32-bit operand at `format`, as the old constructors'
/// `into_word32` and `operand32` read it.
/// A 32-bit literal is respelled in `format` (`constant_word32`, then
/// `operand32`'s `uint32` respelling).
pub(super) fn operand32(format: MachineIntegerType, operand: MachineOperandView<'_>) -> KernelTerm {
    match operand.written_word32() {
        Some(bits) => KernelTerm::machine_word(format, u128::from(bits)),
        None => KernelTerm::written_machine_operand_view(format, operand),
    }
}

/// The unfolded 32-bit node `left op right` at `format`.
fn node32(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_binary_shared(format, op, [left, right])
}

/// A 64-bit shift's constant count, read from a literal of any width.
fn shift_count(view: MachineOperandView<'_>) -> Option<u32> {
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
    match view.written_leaf()? {
        WrittenMachineLeaf::Literal(Int32 | UInt32, bits) => Some(bits as u32),
        WrittenMachineLeaf::Literal(Int64 | UInt64, bits) => u32::try_from(bits as u64).ok(),
        _ => None,
    }
}

/// `inner op c` for the `uint64` operator `op` with a `uint64` literal
/// right operand `c`.
fn uint64_literal_operand(
    view: MachineOperandView<'_>,
    op: MachineBinaryOp,
) -> Option<(MachineOperandView<'_>, u64)> {
    match view.binary() {
        Some((MachineIntegerType::UInt64, found, [inner, taken])) if found == op => {
            match taken.written_literal_bits() {
                Some((MachineIntegerType::UInt64, bits)) => Some((inner, bits as u64)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The non-constant operand and the constant of the `uint64` operator `op`
/// with exactly one constant operand.
fn uint64_constant_operand(
    view: MachineOperandView<'_>,
    op: MachineBinaryOp,
) -> Option<(MachineOperandView<'_>, u64)> {
    match view.binary() {
        Some((MachineIntegerType::UInt64, found, [a, b])) if found == op => {
            match (a.uint64_constant(), b.uint64_constant()) {
                (None, Some(c)) => Some((a, c)),
                (Some(c), None) => Some((b, c)),
                _ => None,
            }
        }
        _ => None,
    }
}

impl KernelTerm {
    /// `left op right` at a 32- or 64-bit or narrow `format`, folded exactly
    /// as `OldMachineTerm::machine_binary` folds it.
    #[cfg_attr(not(test), allow(dead_code))] // First root-operand caller removes this.
    pub(in crate::kernel) fn machine_binary_folded(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        use MachineBinaryOp as Op;
        use MachineIntegerType as Ty;
        match (format, op) {
            (Ty::Int32 | Ty::UInt32, Op::Add) => Self::machine_add_folded32(format, operands),
            (Ty::Int32 | Ty::UInt32, Op::Subtract) => {
                Self::machine_subtract_folded32(format, operands)
            }
            (Ty::Int32 | Ty::UInt32, Op::Multiply) => {
                Self::machine_multiply_folded32(format, operands)
            }
            (Ty::Int32 | Ty::UInt32, _) => Self::machine_binary_folded32(format, op, operands),
            (Ty::Int64, _) => Self::int64_binary_folded(op, operands),
            (Ty::UInt64, _) => Self::uint64_binary_folded(op, operands),
            (Ty::Int8 | Ty::UInt8 | Ty::Int16 | Ty::UInt16, op)
                if crate::kernel::primitives::is_native_narrow_operator(op) =>
            {
                Self::narrow_binary_folded(format, op, operands)
            }
            _ => panic!("no {format:?} machine binary operator yet"),
        }
    }

    /// The unfolded node `left op right` at `format`, as
    /// `OldMachineTerm::written_binary` builds it: a shift's count keeps its
    /// own format.
    fn written_node(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Self {
        let right_format = right.binary_right_format(op, format);
        Self::machine_binary_shared(
            format,
            op,
            [
                Self::written_machine_operand_view(format, left),
                Self::written_machine_operand_view(right_format, right),
            ],
        )
    }

    /// The `int64` operators of `OldMachineTerm::int64_add` and its
    /// siblings: constants (an operation that overflows keeps its constant
    /// operands), `x - x`, and the multiplicative identities.
    fn int64_binary_folded(op: MachineBinaryOp, operands: [MachineOperandView<'_>; 2]) -> Self {
        use MachineBinaryOp as Op;
        use MachineIntegerType::Int64;
        let constant = |value: i64| Self::machine_word(Int64, u128::from(value as u64));
        let [left, right] = operands;
        let values = (left.int64_constant(), right.int64_constant());
        let arithmetic = |evaluate: fn(i64, i64) -> Option<i64>| match values {
            (Some(a), Some(b)) => evaluate(a, b).map(constant).unwrap_or_else(|| {
                Self::machine_binary_shared(Int64, op, [constant(a), constant(b)])
            }),
            _ => Self::written_node(Int64, op, operands),
        };
        match op {
            Op::Add => arithmetic(i64::checked_add),
            Op::Subtract => {
                if Self::written_machine_operand_view(Int64, left)
                    == Self::written_machine_operand_view(Int64, right)
                {
                    return constant(0);
                }
                arithmetic(i64::checked_sub)
            }
            Op::Multiply => match values {
                (_, Some(1)) => Self::written_machine_operand_view(Int64, left),
                (Some(1), _) => Self::written_machine_operand_view(Int64, right),
                (_, Some(0)) | (Some(0), _) => constant(0),
                _ => arithmetic(i64::checked_mul),
            },
            Op::Divide => arithmetic(checked_int64_divide_const),
            Op::Remainder => arithmetic(checked_int64_remainder_const),
            Op::ShiftLeft => match (values.0, shift_count(right)) {
                (Some(value), Some(count)) if value >= 0 && count < 64 => {
                    checked_int64_shift_left(value, count)
                        .map(constant)
                        .unwrap_or_else(|| {
                            Self::machine_binary_shared(
                                Int64,
                                op,
                                [
                                    constant(value),
                                    Self::written_machine_operand_view(
                                        right.binary_right_format(op, Int64),
                                        right,
                                    ),
                                ],
                            )
                        })
                }
                _ => Self::written_node(Int64, op, operands),
            },
            Op::ShiftRight => match (values.0, shift_count(right)) {
                (Some(value), Some(count)) if count < 64 => constant(value >> count),
                _ => Self::written_node(Int64, op, operands),
            },
            Op::BitwiseAnd => arithmetic(|a, b| Some(a & b)),
            Op::BitwiseOr => arithmetic(|a, b| Some(a | b)),
            Op::BitwiseXor => arithmetic(|a, b| Some(a ^ b)),
        }
    }

    /// The `uint64` operators of `OldMachineTerm::uint64_add` and its
    /// siblings: constants, the additive and multiplicative identities,
    /// `(x - c) + c`, `(x + c) - c`, and the mask rules of `&` and `|`.
    fn uint64_binary_folded(op: MachineBinaryOp, operands: [MachineOperandView<'_>; 2]) -> Self {
        use MachineBinaryOp as Op;
        use MachineIntegerType::UInt64;
        let constant = |value: u64| Self::machine_word(UInt64, u128::from(value));
        let root = |view| Self::written_machine_operand_view(UInt64, view);
        let literal = |view: MachineOperandView<'_>| match view.written_literal_bits() {
            Some((UInt64, bits)) => Some(bits as u64),
            _ => None,
        };
        let [left, right] = operands;
        let values = (left.uint64_constant(), right.uint64_constant());
        let arithmetic = |evaluate: fn(u64, u64) -> Option<u64>| match values {
            (Some(a), Some(b)) => evaluate(a, b).map(constant).unwrap_or_else(|| {
                Self::machine_binary_shared(UInt64, op, [constant(a), constant(b)])
            }),
            _ => Self::written_node(UInt64, op, operands),
        };
        match op {
            Op::Add => {
                if literal(left) == Some(0) {
                    return root(right);
                }
                if literal(right) == Some(0) {
                    return root(left);
                }
                if let (Some((inner, taken)), Some(added)) =
                    (uint64_literal_operand(left, Op::Subtract), literal(right))
                    && taken == added
                {
                    return root(inner);
                }
                arithmetic(|a, b| Some(a.wrapping_add(b)))
            }
            Op::Subtract => {
                if literal(right) == Some(0) {
                    return root(left);
                }
                if let (Some(a), Some(b)) = (left.variable(), right.variable())
                    && a == b
                {
                    return constant(0);
                }
                if let (Some((inner, added)), Some(taken)) =
                    (uint64_literal_operand(left, Op::Add), literal(right))
                    && added == taken
                {
                    return root(inner);
                }
                arithmetic(|a, b| Some(a.wrapping_sub(b)))
            }
            Op::Multiply => match values {
                (_, Some(1)) => root(left),
                (Some(1), _) => root(right),
                (_, Some(0)) | (Some(0), _) => constant(0),
                _ => arithmetic(|a, b| Some(a.wrapping_mul(b))),
            },
            Op::Divide => arithmetic(checked_uint64_divide_const),
            Op::Remainder => arithmetic(checked_uint64_remainder_const),
            Op::ShiftLeft => match (values.0, shift_count(right)) {
                (Some(value), Some(count)) if count < 64 => constant(value.wrapping_shl(count)),
                _ => Self::written_node(UInt64, op, operands),
            },
            Op::ShiftRight => match (values.0, shift_count(right)) {
                (Some(value), Some(count)) if count < 64 => constant(value >> count),
                _ => Self::written_node(UInt64, op, operands),
            },
            Op::BitwiseAnd => Self::uint64_and_folded(left, right),
            Op::BitwiseOr => Self::uint64_or_folded(left, right),
            Op::BitwiseXor => arithmetic(|a, b| Some(a ^ b)),
        }
    }

    /// `left & right` at `uint64`: a mask of a masked term masks by the
    /// intersection, a mask distributes over an or with a constant, and
    /// zero absorbs.
    fn uint64_and_folded(left: MachineOperandView<'_>, right: MachineOperandView<'_>) -> Self {
        use MachineBinaryOp as Op;
        use MachineIntegerType::UInt64;
        use MachineOperandView as V;
        let constant = |value: u64| Self::machine_word(UInt64, u128::from(value));
        let outer = right.uint64_constant();
        if let (Some((inner, mask)), Some(outer)) =
            (uint64_constant_operand(left, Op::BitwiseAnd), outer)
        {
            let combined = constant(mask & outer);
            return Self::uint64_and_folded(inner, V::Shared(&combined));
        }
        if outer == Some(0) || left.uint64_constant() == Some(0) {
            return constant(0);
        }
        if let (Some((other, value)), Some(mask)) =
            (uint64_constant_operand(left, Op::BitwiseOr), outer)
        {
            let mask_root = constant(mask);
            let masked = Self::uint64_and_folded(other, V::Shared(&mask_root));
            let tag = constant(value & mask);
            return Self::uint64_or_folded(V::Shared(&masked), V::Shared(&tag));
        }
        match (left.uint64_constant(), outer) {
            (Some(a), Some(b)) => constant(a & b),
            _ => Self::written_node(UInt64, Op::BitwiseAnd, [left, right]),
        }
    }

    /// `left | right` at `uint64`: an or that covers a masked term's mask is
    /// the constant, and zero is the identity.
    fn uint64_or_folded(left: MachineOperandView<'_>, right: MachineOperandView<'_>) -> Self {
        use MachineIntegerType::UInt64;
        let constant = |value: u64| Self::machine_word(UInt64, u128::from(value));
        if let (Some((UInt64, MachineBinaryOp::BitwiseAnd, [a, b])), Some(value)) =
            (left.binary(), right.uint64_constant())
            && let Some(mask) = a.uint64_constant().or_else(|| b.uint64_constant())
            && mask & !value == 0
        {
            return constant(value);
        }
        if left.uint64_constant() == Some(0) {
            return Self::written_machine_operand_view(UInt64, right);
        }
        if right.uint64_constant() == Some(0) {
            return Self::written_machine_operand_view(UInt64, left);
        }
        match (left.uint64_constant(), right.uint64_constant()) {
            (Some(a), Some(b)) => constant(a | b),
            _ => Self::written_node(UInt64, MachineBinaryOp::BitwiseOr, [left, right]),
        }
    }

    /// `left op right` at an 8- or 16-bit `format`: two constants of the
    /// format fold modulo 2^N, a shift by a constant 32-bit count folds.
    fn narrow_binary_folded(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let narrow = |view: MachineOperandView<'_>| match view.written_literal_bits() {
            Some((found, bits)) if found == format => Some(bits),
            _ => None,
        };
        let [left, right] = operands;
        let count = || {
            (op == MachineBinaryOp::ShiftLeft)
                .then(|| right.word32_constant().map(u128::from))
                .flatten()
        };
        let folded =
            narrow(left).and_then(|a| op.evaluate_narrow(format, a, narrow(right).or_else(count)?));
        match folded {
            Some(bits) => Self::machine_word(format, bits & format.format().mask()),
            None => Self::written_node(format, op, operands),
        }
    }

    /// The 32-bit division, remainder, shift and bitwise operators.
    fn machine_binary_folded32(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Self {
        use MachineBinaryOp as Op;
        let signed = format == MachineIntegerType::Int32;
        // The signed operators read their operands' words (`into_word32`);
        // the unsigned ones respell an `int32` constant at `uint32`.
        let operand = |view| operand32(format, view);
        let (left, right) = (operand(left), operand(right));
        let constant = |bits: u32| Self::machine_word(format, u128::from(bits));
        let words = (word32(&left), word32(&right));
        let checked = |evaluate: fn(u32, u32) -> Option<u32>| match words {
            (Some(a), Some(b)) => Some(evaluate(a, b).map(constant).unwrap_or_else(|| {
                if signed {
                    node32(format, op, constant(a), constant(b))
                } else {
                    node32(format, op, left.clone(), right.clone())
                }
            })),
            _ => None,
        };
        match op {
            Op::Divide => {
                let evaluate = if signed {
                    checked_signed_divide_const
                } else {
                    checked_unsigned_divide_const
                };
                checked(evaluate).unwrap_or_else(|| match words {
                    (_, Some(1)) => left.clone(),
                    _ => node32(format, op, left.clone(), right.clone()),
                })
            }
            Op::Remainder => {
                let evaluate = if signed {
                    checked_signed_remainder_const
                } else {
                    checked_unsigned_remainder_const
                };
                checked(evaluate).unwrap_or_else(|| node32(format, op, left.clone(), right.clone()))
            }
            Op::ShiftLeft if signed => checked(checked_signed_shift_left_const)
                .unwrap_or_else(|| node32(format, op, left.clone(), right.clone())),
            Op::ShiftLeft => match words {
                (Some(bits), Some(count)) if checked_shift_count_const(count).is_some() => {
                    constant(bits.wrapping_shl(count))
                }
                (_, Some(0)) => left,
                _ => node32(format, op, left, right),
            },
            Op::ShiftRight => {
                let evaluate = if signed {
                    checked_arithmetic_shift_right_const
                } else {
                    checked_logical_shift_right_const
                };
                checked(evaluate).unwrap_or_else(|| match words {
                    (_, Some(0)) => left.clone(),
                    _ => node32(format, op, left.clone(), right.clone()),
                })
            }
            Op::BitwiseAnd => match words {
                (Some(a), Some(b)) => constant(a & b),
                (_, Some(u32::MAX)) => left,
                (Some(u32::MAX), _) => right,
                (_, Some(0)) | (Some(0), _) => constant(0),
                _ if left == right => left,
                _ => node32(format, op, left, right),
            },
            Op::BitwiseOr => match words {
                (Some(a), Some(b)) => constant(a | b),
                (_, Some(0)) => left,
                (Some(0), _) => right,
                (_, Some(u32::MAX)) | (Some(u32::MAX), _) => constant(u32::MAX),
                _ if left == right => left,
                _ => node32(format, op, left, right),
            },
            Op::BitwiseXor => Self::checked_word32_xor(format, left, right),
            Op::Add | Op::Subtract | Op::Multiply => unreachable!("ring operators"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use MachineIntegerType::{Int32, UInt32};

    const OPERATORS: [MachineBinaryOp; 10] = [
        MachineBinaryOp::Add,
        MachineBinaryOp::Subtract,
        MachineBinaryOp::Multiply,
        MachineBinaryOp::Divide,
        MachineBinaryOp::Remainder,
        MachineBinaryOp::ShiftLeft,
        MachineBinaryOp::ShiftRight,
        MachineBinaryOp::BitwiseAnd,
        MachineBinaryOp::BitwiseOr,
        MachineBinaryOp::BitwiseXor,
    ];

    /// Each operand with the format its root is stored at.
    fn pool32() -> Vec<(MachineIntegerType, OldMachineTerm)> {
        let x = OldMachineTerm::var(Variable(1_018_001));
        let y = OldMachineTerm::var(Variable(1_018_002));
        let words = [
            0u32,
            1,
            2,
            5,
            31,
            32,
            33,
            0x7fff_ffff,
            0x8000_0000,
            (-5i32) as u32,
            u32::MAX,
        ];
        let node = |format, op, a: &OldMachineTerm, b: &OldMachineTerm| {
            OldMachineTerm::written_binary(format, op, a.clone(), b.clone())
        };
        let mut pool = Vec::new();
        for bits in words {
            pool.push((Int32, OldMachineTerm::constant(bits)));
            pool.push((UInt32, OldMachineTerm::uint32_constant(bits)));
        }
        pool.extend([
            (Int32, x.clone()),
            (Int32, y.clone()),
            (Int32, node(Int32, MachineBinaryOp::Add, &x, &y)),
            (
                UInt32,
                node(
                    UInt32,
                    MachineBinaryOp::BitwiseAnd,
                    &x,
                    &OldMachineTerm::uint32_constant(7),
                ),
            ),
            (
                Int32,
                OldMachineTerm::written_unary(Int32, MachineUnaryOp::BitwiseNot, x.clone()),
            ),
        ]);
        pool
    }

    fn assert_binary_parity(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        (left_format, left): &(MachineIntegerType, OldMachineTerm),
        (right_format, right): &(MachineIntegerType, OldMachineTerm),
    ) {
        let expected = StoredMachineTerm::new(
            format,
            OldMachineTerm::machine_binary(format, op, left.clone(), right.clone()),
        );
        let left = StoredMachineTerm::new(*left_format, left.clone());
        let right = StoredMachineTerm::new(*right_format, right.clone());
        let root = KernelTerm::machine_binary_folded(
            format,
            op,
            [left.operand_view(), right.operand_view()],
        );
        let actual = StoredMachineTerm::from_root(root).expect("machine word");
        assert_eq!(
            format!("{actual:?}"),
            format!("{expected:?}"),
            "{format:?} {op:?}: {left:?}, {right:?}"
        );
        assert_eq!(actual, expected, "{format:?} {op:?}: {left:?}, {right:?}");
    }

    fn variable(format: MachineIntegerType, id: u64) -> OldMachineTerm {
        StoredMachineTerm::from_root(crate::kernel::test_terms::machine_variable(
            format,
            Variable(id),
        ))
        .expect("machine variable")
        .old_form()
        .clone()
    }

    fn pool64() -> Vec<(MachineIntegerType, OldMachineTerm)> {
        use MachineBinaryOp as Op;
        use MachineIntegerType::{Int64, UInt64};
        let x = variable(Int64, 1_018_011);
        let y = variable(Int64, 1_018_012);
        let u = variable(UInt64, 1_018_013);
        let v = variable(UInt64, 1_018_014);
        let w = OldMachineTerm::var(Variable(1_018_015));
        let node = |format, op, a: &OldMachineTerm, b: &OldMachineTerm| {
            OldMachineTerm::written_binary(format, op, a.clone(), b.clone())
        };
        let mut pool = Vec::new();
        for value in [0i64, 1, 2, 5, -1, -5, 63, 64, 65, i64::MAX, i64::MIN] {
            pool.push((Int64, OldMachineTerm::int64_constant(value)));
            pool.push((UInt64, OldMachineTerm::uint64_constant(value as u64)));
        }
        for bits in [0u32, 3, 63, 64, u32::MAX] {
            pool.push((Int32, OldMachineTerm::constant(bits)));
        }
        let three = OldMachineTerm::uint64_constant(3);
        let six = OldMachineTerm::uint64_constant(6);
        let selected = OldMachineTerm::If {
            condition: StoredConditionTerm::constant(true),
            then_term: Box::new(OldMachineTerm::int64_constant(9)),
            else_term: Box::new(x.clone()),
        };
        pool.extend([
            (Int64, x.clone()),
            (Int64, y.clone()),
            (UInt64, u.clone()),
            (UInt64, v.clone()),
            (Int32, w.clone()),
            (Int64, node(Int64, Op::Add, &x, &y)),
            (Int64, OldMachineTerm::int64_from_32(w.clone())),
            (
                Int64,
                OldMachineTerm::int64_from_32(OldMachineTerm::constant(7)),
            ),
            (
                Int64,
                OldMachineTerm::int64_from_uint32(OldMachineTerm::constant(u32::MAX)),
            ),
            (
                UInt64,
                OldMachineTerm::uint64_from_32(OldMachineTerm::constant(7)),
            ),
            (UInt64, OldMachineTerm::uint64_from_int64(x.clone())),
            (Int64, selected),
            (UInt64, node(UInt64, Op::Subtract, &u, &three)),
            (UInt64, node(UInt64, Op::Add, &u, &three)),
            (UInt64, node(UInt64, Op::BitwiseAnd, &u, &six)),
            (UInt64, node(UInt64, Op::BitwiseAnd, &three, &v)),
            (UInt64, node(UInt64, Op::BitwiseOr, &u, &three)),
            (UInt64, node(UInt64, Op::Add, &three, &six)),
            (
                Int64,
                OldMachineTerm::written_unary(Int64, MachineUnaryOp::BitwiseNot, x.clone()),
            ),
        ]);
        pool
    }

    #[test]
    fn binary_64_bit_operators_over_roots_match_the_written_constructors() {
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let pool = pool64();
        for format in [Int64, UInt64] {
            for op in OPERATORS {
                for left in pool.iter().filter(|(found, _)| *found == format) {
                    for right in &pool {
                        if !op.is_shift() && right.0 != format {
                            continue;
                        }
                        assert_binary_parity(format, op, left, right);
                    }
                }
            }
        }
    }

    #[test]
    fn binary_narrow_operators_over_roots_match_the_written_constructors() {
        use MachineIntegerType::{Int8, Int16, UInt8, UInt16};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int8, UInt8, Int16, UInt16] {
            let mut pool: Vec<_> = [0u128, 1, 2, 7, 8, 0x7f, 0x80, 0xff, 0x7fff, 0xffff]
                .into_iter()
                .filter(|bits| *bits <= format.format().mask())
                .map(|bits| (format, OldMachineTerm::narrow_constant(format, bits)))
                .collect();
            pool.push((format, variable(format, 1_018_021)));
            let counts = [0u32, 3, 8, 16, 40].map(|bits| (Int32, OldMachineTerm::constant(bits)));
            for op in OPERATORS
                .into_iter()
                .filter(|op| crate::kernel::primitives::is_native_narrow_operator(*op))
            {
                for left in &pool {
                    for right in pool.iter().chain(&counts) {
                        if op != MachineBinaryOp::ShiftLeft && right.0 != format {
                            continue;
                        }
                        assert_binary_parity(format, op, left, right);
                    }
                }
            }
        }
    }

    #[test]
    fn binary_32_bit_operators_over_roots_match_the_written_constructors() {
        let _session = crate::kernel::VerificationSession::enter();
        let pool = pool32();
        for format in [Int32, UInt32] {
            for op in OPERATORS {
                for left in &pool {
                    for right in &pool {
                        assert_binary_parity(format, op, left, right);
                    }
                }
            }
        }
    }
}
