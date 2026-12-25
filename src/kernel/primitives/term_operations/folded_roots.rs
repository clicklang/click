//! Machine operators and conversion folds over typed operands.

use super::*;

/// Spell 32-bit constants at the operator's format and keep other roots intact.
#[track_caller]
pub(super) fn operand32(format: MachineIntegerType, operand: MachineOperandView<'_>) -> KernelTerm {
    use crate::kernel::machine_integer::format_audit::{self, WordIdentity};
    use MachineIntegerType::{Int32, UInt32};
    match operand.written_literal_bits() {
        Some((source @ (Int32 | UInt32), bits)) => {
            if source == UInt32 && format == Int32 {
                format_audit::record(
                    WordIdentity::UInt32ConstantPeeled,
                    std::panic::Location::caller(),
                );
            }
            KernelTerm::machine_word(format, u128::from(bits as u32))
        }
        _ => KernelTerm::written_machine_operand_view(format, operand),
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
    /// `left op right` at `format`, with the operator's constructor folds.
    pub(in crate::kernel) fn folded_word(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> KernelTerm {
        Self::machine_binary_folded(
            format,
            op,
            [
                MachineOperandView::Shared(left),
                MachineOperandView::Shared(right),
            ],
        )
    }

    /// Fold a word operation at its declared width. Narrow operations that
    /// require integer promotion must be promoted by the caller.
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
            (Ty::UInt128, op) if op.is_uint128_operator() => {
                Self::modular_binary_folded(format, op, operands)
            }
            (Ty::Int8 | Ty::UInt8 | Ty::Int16 | Ty::UInt16, op)
                if crate::kernel::primitives::is_native_narrow_operator(op) =>
            {
                Self::modular_binary_folded(format, op, operands)
            }
            _ => panic!("no {format:?} machine binary operator yet"),
        }
    }

    /// Read the same 64 bits as a signed value. Respell a literal or a
    /// widening directly, preserving the source sign of the extension.
    pub(in crate::kernel) fn int64_from_uint64_bits(operand: MachineOperandView<'_>) -> Self {
        use MachineCastSpelling as E;
        use MachineIntegerType::{Int32, Int64, UInt32};
        if let Some((MachineIntegerType::UInt64, bits)) = operand.written_literal_bits() {
            return Self::machine_word(Int64, bits);
        }
        match operand.cast() {
            Some((E::UInt64FromInt64, _, _, inner)) => {
                Self::written_machine_operand_view(Int64, inner)
            }
            Some((E::UInt64From32, _, _, inner)) => {
                Self::machine_cast_folded(E::Int64FromUInt32, UInt32, Int64, inner)
            }
            Some((E::UInt64FromInt32, _, _, inner)) => {
                Self::machine_cast_folded(E::Int64From32, Int32, Int64, inner)
            }
            _ => Self::written_machine_operand_view(Int64, operand),
        }
    }

    /// Logical arithmetic folds pairs of 32-bit or 64-bit literals.
    /// Other pairs keep the operator and use its format for word32 literals.
    pub(in crate::kernel) fn logical_machine_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        use MachineIntegerType as Ty;
        let literal = |operand: MachineOperandView<'_>| {
            matches!(
                operand.written_literal_bits(),
                Some((Ty::Int32 | Ty::UInt32 | Ty::Int64 | Ty::UInt64, _))
            )
        };
        if operands.into_iter().all(literal) {
            return Self::machine_binary_folded(format, op, operands);
        }
        if format.bits() == 32 {
            let [left, right] = operands.map(|operand| operand32(format, operand));
            return Self::written_node(
                format,
                op,
                [
                    MachineOperandView::Shared(&left),
                    MachineOperandView::Shared(&right),
                ],
            );
        }
        Self::written_node(format, op, operands)
    }

    /// An unfolded shift keeps its count's own format.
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

    /// Fold checked signed arithmetic, self-subtraction and multiplication
    /// by zero or one. On overflow keep the operator and both constants.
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

    /// Fold unsigned arithmetic modulo 2^64, cancel opposite offsets
    /// with equal literals and combine adjacent bit masks.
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

    /// Literal pairs fold modulo 2^N at a narrow format or uint128.
    /// A narrow left shift also accepts a constant 32-bit count.
    fn modular_binary_folded(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let literal = |view: MachineOperandView<'_>| match view.written_literal_bits() {
            Some((found, bits)) if found == format => Some(bits),
            _ => None,
        };
        let [left, right] = operands;
        let count = || {
            (op == MachineBinaryOp::ShiftLeft)
                .then(|| right.word32_constant().map(u128::from))
                .flatten()
        };
        let folded = literal(left)
            .and_then(|a| op.evaluate_modular(format, a, literal(right).or_else(count)?));
        match folded {
            Some(bits) => Self::machine_word(format, bits & format.mask()),
            None => Self::written_node(format, op, operands),
        }
    }

    /// Complement a constant at its width. Two complements at the same
    /// 32-bit format cancel.
    pub(in crate::kernel) fn machine_unary_folded(
        format: MachineIntegerType,
        op: MachineUnaryOp,
        operand: MachineOperandView<'_>,
    ) -> Self {
        use MachineIntegerType as Ty;
        let MachineUnaryOp::BitwiseNot = op;
        let written = |root: Self| Self::machine_unary_shared(format, op, root);
        match format {
            Ty::Int32 | Ty::UInt32 => {
                let root = operand32(
                    format,
                    MachineOperandView::Shared(&Self::written_machine_operand_view(
                        format, operand,
                    )),
                );
                if let Some(bits) = word32(&root) {
                    return Self::machine_word(format, u128::from(!bits));
                }
                match root.node() {
                    KernelTermNode::MachineUnary {
                        format: found,
                        operand: child,
                        ..
                    } if *found == format => child.clone(),
                    _ => written(root),
                }
            }
            Ty::Int64 => match operand.int64_constant() {
                Some(value) => Self::machine_word(format, u128::from(!value as u64)),
                None => written(Self::written_machine_operand_view(format, operand)),
            },
            Ty::UInt64 => match operand.uint64_constant() {
                Some(value) => Self::machine_word(format, u128::from(!value)),
                None => written(Self::written_machine_operand_view(format, operand)),
            },
            Ty::Int8 | Ty::UInt8 | Ty::Int16 | Ty::UInt16 | Ty::UInt128 => {
                match operand.written_literal_bits() {
                    Some((found, bits)) if found == format => {
                        Self::machine_word(format, !bits & format.mask())
                    }
                    _ => written(Self::written_machine_operand_view(format, operand)),
                }
            }
            _ => panic!("no {format:?} machine unary operator yet"),
        }
    }

    /// The conversion `encoding` from `source` to `destination` of
    /// `operand`, folded exactly as the old cast constructor of that spelling
    /// folds it (`BitvectorUnaryOp::Cast::build`): a typed spelling takes its
    /// own formats.
    pub fn machine_cast_folded(
        encoding: MachineCastSpelling,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> Self {
        use MachineCastSpelling as E;
        use MachineIntegerType as Ty;
        let (source, destination) = encoding.legacy_formats().unwrap_or((source, destination));
        // A typed 32-to-64-bit extension of `operand`'s word.
        let extend = |encoding: E, extend: fn(u32) -> u64, already: Ty| {
            // The child type participates in the index root's identity. Read
            // it at the cast source, just as checking and import do, so the
            // same heap cell keeps its effective type across producers.
            let root = operand32(source, operand);
            match MachineOperandView::Shared(&root).written_literal_bits() {
                Some((found, bits)) if found == source => {
                    return Self::machine_word(destination, u128::from(extend(bits as u32)));
                }
                Some((found, _)) if found == already => return root,
                _ => {}
            }
            match root.node() {
                KernelTermNode::MachineCast {
                    encoding: found, ..
                } if *found == encoding => root,
                _ => Self::machine_cast_shared(encoding, source, destination, root),
            }
        };
        match encoding {
            E::Generic => {
                use crate::kernel::primitives::machine_integer::{
                    is_narrow_widening32, is_sign_cast32,
                };
                // A symbolic widening keeps the whole narrower operand. A
                // sign cast likewise keeps a round trip through the other sign.
                // Literal folding and conversions across observations stay below.
                let widening = is_narrow_widening32(source, destination);
                if (widening || is_sign_cast32(source, destination))
                    && let MachineOperandView::Shared(root) = operand
                    && root.ty() == &KernelType::Program(source.program_type())
                    && match root.node() {
                        KernelTermNode::Variable(_)
                        | KernelTermNode::MachineUnary { .. }
                        | KernelTermNode::MachineBinary { .. } => true,
                        KernelTermNode::MachineCast {
                            encoding: E::Generic,
                            source: from,
                            destination: to,
                            ..
                        } => *to == source && (widening || *from == destination),
                        _ => false,
                    }
                {
                    return Self::machine_cast_shared(encoding, source, destination, root.clone());
                }
                Self::generic_cast_folded(source, destination, operand)
            }
            E::Int64From32 => extend(encoding, |bits| bits as i32 as i64 as u64, Ty::Int64),
            E::UInt64From32 => extend(encoding, u64::from, Ty::UInt64),
            E::Int64FromUInt32 => extend(encoding, u64::from, Ty::Int64),
            E::UInt64FromInt32 => extend(encoding, |bits| bits as i32 as i64 as u64, Ty::UInt64),
            E::UInt64FromInt64 => {
                let root = Self::written_machine_operand_view(source, operand);
                match MachineOperandView::Shared(&root).written_literal_bits() {
                    Some((Ty::Int64, bits)) => Self::machine_word(destination, bits),
                    Some((Ty::UInt64, _)) => root,
                    _ => match root.node() {
                        KernelTermNode::MachineCast {
                            encoding: found, ..
                        } if *found == encoding => root,
                        _ => Self::machine_cast_shared(encoding, source, destination, root),
                    },
                }
            }
            E::UInt32From64 => {
                Self::written_machine_operand_view(source, operand).checking_low_word()
            }
        }
    }

    /// Fold an identity or constant, select the typed 32-to-64-bit
    /// extension, or compose adjacent casts through a 32-bit word.
    /// Otherwise retain the generic cast.
    fn generic_cast_folded(
        source: MachineIntegerType,
        destination: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> Self {
        use crate::kernel::machine_integer::conversion::extension_encoding;
        crate::instrumentation::record_deterministic_work(1);
        if source == destination {
            return Self::written_machine_operand_view(destination, operand);
        }
        if let Some(constant) = operand
            .written_literal()
            .and_then(|literal| literal.constant_at(source))
        {
            return Self::machine_word(destination, constant.convert_modulo(destination).bits());
        }
        if let Some(encoding) = extension_encoding(source, destination) {
            return Self::machine_cast_folded(encoding, source, destination, operand);
        }
        let root = Self::written_machine_operand_view(source, operand);
        if let Some((MachineCastSpelling::Generic, original, intermediate, inner)) =
            MachineOperandView::Shared(&root).cast()
            && original.carrier_bytes() == 4
            && source.carrier_bytes() == 4
            && destination.carrier_bytes() == 4
            && intermediate == source
            && destination.bits() <= intermediate.bits()
            && !(original == destination
                && crate::kernel::primitives::machine_integer::is_sign_cast32(
                    original,
                    intermediate,
                ))
        {
            return Self::generic_cast_folded(original, destination, inner);
        }
        Self::machine_cast_shared(MachineCastSpelling::Generic, source, destination, root)
    }

    /// The 32-bit division, remainder, shift and bitwise operators.
    fn machine_binary_folded32(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Self {
        use MachineBinaryOp as Op;
        let signed = format == MachineIntegerType::Int32;
        // Each operator reads a 32-bit literal at its own signedness.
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

    fn fold_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> KernelTerm {
        let exports = KernelTermExport::machine_export_count();
        let root = KernelTerm::machine_binary_folded(
            format,
            op,
            [left, right].map(MachineOperandView::Shared),
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        root
    }

    #[test]
    fn binary_results_and_residual_operations_keep_the_declared_width() {
        use crate::kernel::test_terms::machine_variable;
        use MachineBinaryOp::*;
        use MachineIntegerType::{Int8, Int16, Int64, UInt8, UInt16, UInt64, UInt128};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, UInt128,
        ] {
            let literal = |bits| KernelTerm::machine_word(format, bits);
            let [x, y] = [1_018_001, 1_018_002].map(|id| machine_variable(format, Variable(id)));
            let narrow = format.bits() < 32;
            for (op, answer) in [
                (Add, 5),
                (Subtract, 1),
                (Multiply, 6),
                (Divide, 1),
                (Remainder, 1),
                (ShiftLeft, 12),
                (ShiftRight, 0),
                (BitwiseAnd, 2),
                (BitwiseOr, 3),
                (BitwiseXor, 1),
            ] {
                if (narrow && matches!(op, Divide | Remainder | ShiftRight))
                    || (format == UInt128 && !op.is_uint128_operator())
                {
                    continue;
                }
                assert_eq!(
                    fold_binary(format, op, &literal(3), &literal(2)),
                    literal(answer),
                    "{format:?} {op:?}",
                );
                assert_eq!(
                    fold_binary(format, op, &x, &y),
                    KernelTerm::machine_binary_shared(format, op, [x.clone(), y.clone()]),
                    "{format:?} {op:?}",
                );
            }
            if format != Int64 {
                let mask = format.mask();
                for (op, a, b, expected) in [
                    (Add, mask, 2, 1),
                    (Subtract, 0, 1, mask),
                    (Multiply, mask, 3, mask - 2),
                ] {
                    assert_eq!(
                        fold_binary(format, op, &literal(a), &literal(b)),
                        literal(expected)
                    );
                }
            }
        }
    }

    #[test]
    fn word_division_and_shifts_keep_signedness_and_refuse_undefined_folds() {
        use MachineBinaryOp::*;
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int32, UInt32, Int64, UInt64] {
            let signed = matches!(format, Int32 | Int64);
            let mask = format.mask();
            let high = (mask >> 1) + 1;
            let width = u128::from(format.bits());
            let literal = |bits| KernelTerm::machine_word(format, bits);
            let folded = |op, a, b| fold_binary(format, op, &literal(a), &literal(b));
            let residual = |op, a, b| {
                assert_eq!(
                    folded(op, a, b),
                    KernelTerm::machine_binary_shared(format, op, [literal(a), literal(b)]),
                    "{format:?} {op:?} {a} {b}",
                );
            };
            for op in [Divide, Remainder] {
                residual(op, 5, 0);
                if signed {
                    residual(op, high, mask);
                }
            }
            for op in [ShiftLeft, ShiftRight] {
                for count in [width, width + 1, mask] {
                    residual(op, 5, count);
                }
            }
            // The bit pattern for -5 is also an odd unsigned word.
            let bits = mask - 4;
            if signed {
                assert_eq!(folded(Divide, bits, 2), literal(mask - 1));
                assert_eq!(folded(Remainder, bits, 2), literal(mask));
                assert_eq!(folded(ShiftRight, bits, 1), literal(mask - 2));
                residual(ShiftLeft, bits, 1);
                residual(ShiftLeft, 1, width - 1);
            } else {
                assert_eq!(folded(Divide, bits, 2), literal(bits >> 1));
                assert_eq!(folded(Remainder, bits, 2), literal(1));
                assert_eq!(folded(ShiftRight, bits, 1), literal(bits >> 1));
                assert_eq!(folded(ShiftLeft, 1, width - 1), literal(high));
            }
            if format == Int64 {
                residual(Add, high - 1, 1);
                residual(Subtract, high, 1);
                residual(Multiply, high / 2, 2);
            }
        }
    }

    #[test]
    fn a_shift_count_keeps_its_word_type_when_the_result_has_another_width() {
        use MachineBinaryOp::ShiftLeft;
        use MachineIntegerType::{Int8, Int16, Int64, UInt8, UInt16, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int8, UInt8, Int16, UInt16, Int64, UInt64] {
            let one = KernelTerm::machine_word(format, 1);
            let count = |bits| KernelTerm::machine_word(Int32, bits);
            assert_eq!(
                fold_binary(format, ShiftLeft, &one, &count(3)),
                KernelTerm::machine_word(format, 8)
            );
            let invalid = count(u128::from(format.bits()));
            assert_eq!(
                fold_binary(format, ShiftLeft, &one, &invalid),
                KernelTerm::machine_binary_shared(format, ShiftLeft, [one, invalid]),
            );
        }
    }

    #[test]
    fn complements_truncate_to_the_result_width_and_cancel_only_at_word32() {
        use crate::kernel::test_terms as t;
        use MachineIntegerType::{Int8, Int16, Int64, UInt8, UInt16, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for format in [Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64] {
            let op = MachineUnaryOp::BitwiseNot;
            let fold = |root: &KernelTerm| {
                KernelTerm::machine_unary_folded(format, op, MachineOperandView::Shared(root))
            };
            let mask = format.mask();
            for bits in [0, 1, 0x80, mask / 2, mask] {
                let input = KernelTerm::machine_word(format, bits);
                let complement = fold(&input);
                assert_eq!(complement, KernelTerm::machine_word(format, mask ^ bits));
                assert_eq!(fold(&complement), input);
            }
            let x = t::machine_variable(format, Variable(1_018_032));
            let complement = fold(&x);
            assert_eq!(
                complement,
                KernelTerm::machine_unary_shared(format, op, x.clone())
            );
            let expected = if format.bits() == 32 {
                x
            } else {
                KernelTerm::machine_unary_shared(format, op, complement.clone())
            };
            assert_eq!(fold(&complement), expected);
        }
        for (from, to) in [(Int32, UInt32), (UInt32, Int32)] {
            let root = KernelTerm::machine_word(from, 0x8000_0000);
            let complement = KernelTerm::machine_unary_folded(
                to,
                MachineUnaryOp::BitwiseNot,
                MachineOperandView::Shared(&root),
            );
            assert_eq!(complement, KernelTerm::machine_word(to, 0x7fff_ffff));
        }
        assert_eq!(exports, KernelTermExport::machine_export_count());
    }

    #[test]
    fn extension_folds_use_the_source_sign_and_low_words_keep_their_carrier() {
        use crate::kernel::test_terms as t;
        use MachineCastSpelling as E;
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        let bits = 0x8000_0001;
        let signed = 0xffff_ffff_8000_0001;
        for (encoding, source, destination, result) in [
            (E::Int64From32, Int32, Int64, signed),
            (E::UInt64From32, UInt32, UInt64, bits),
            (E::Int64FromUInt32, UInt32, Int64, bits),
            (E::UInt64FromInt32, Int32, UInt64, signed),
            (E::UInt64FromInt64, Int64, UInt64, bits),
        ] {
            let fold = |root: &KernelTerm| {
                KernelTerm::machine_cast_folded(
                    encoding,
                    source,
                    destination,
                    MachineOperandView::Shared(root),
                )
            };
            assert_eq!(
                fold(&KernelTerm::machine_word(source, bits)),
                KernelTerm::machine_word(destination, result)
            );
            let x = t::machine_variable(source, Variable(1_018_033));
            let cast = fold(&x);
            assert_eq!(
                cast,
                KernelTerm::machine_cast_shared(encoding, source, destination, x.clone())
            );
            // An existing conversion observed as a source word must not acquire a second cast.
            let source_word = cast.with_machine_observation_type(source);
            assert_eq!(fold(&source_word), source_word);
            if source.bits() == 32 {
                let low = KernelTerm::machine_cast_folded(
                    E::UInt32From64,
                    UInt64,
                    UInt32,
                    MachineOperandView::Shared(&cast),
                );
                assert_eq!(low, x.with_machine_observation_type(Int32));
            }
        }
        let full = KernelTerm::machine_word(UInt64, signed);
        let low = KernelTerm::machine_cast_folded(
            E::UInt32From64,
            UInt64,
            UInt32,
            MachineOperandView::Shared(&full),
        );
        assert_eq!(low, t::int32_literal(bits as u32));
        assert_eq!(exports, KernelTermExport::machine_export_count());
    }

    #[test]
    fn generic_cast_folds_keep_explicit_sign_pairs_and_collapse_narrowings() {
        use crate::kernel::test_terms as t;
        use MachineCastSpelling::Generic;
        use MachineIntegerType::{Int8, Int16, UInt8, UInt16, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        let convert = |from, to, operand: &KernelTerm| {
            KernelTerm::machine_cast_folded(Generic, from, to, MachineOperandView::Shared(operand))
        };
        for (source, destination, input, answer) in [
            (Int8, UInt64, 0xff, u128::from(u64::MAX)),
            (UInt8, Int16, 0xff, 0xff),
            (Int16, UInt32, 0x8000, 0xffff_8000),
            (UInt16, Int8, 0x180, 0x80),
            (UInt64, UInt16, 0xabcd_1234, 0x1234),
        ] {
            let value = KernelTerm::machine_word(source, input);
            assert_eq!(
                convert(source, destination, &value),
                KernelTerm::machine_word(destination, answer)
            );
        }
        let x = t::int32_variable(1_018_034);
        let unsigned = convert(Int32, UInt32, &x);
        assert_eq!(
            unsigned,
            KernelTerm::machine_cast_shared(Generic, Int32, UInt32, x.clone())
        );
        let signed = convert(UInt32, Int32, &unsigned);
        assert_eq!(
            signed,
            KernelTerm::machine_cast_shared(Generic, UInt32, Int32, unsigned)
        );
        let half = convert(Int32, UInt16, &x);
        assert_eq!(
            convert(UInt16, UInt8, &half),
            KernelTerm::machine_cast_shared(Generic, Int32, UInt8, x)
        );
        assert_eq!(exports, KernelTermExport::machine_export_count());
    }

    #[test]
    fn signed_readings_of_uint64_bits_keep_the_written_answers() {
        use crate::kernel::test_terms::{machine_literal, machine_variable};
        use MachineCastSpelling as E;
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let reading = |root: &KernelTerm| {
            KernelTerm::int64_from_uint64_bits(MachineOperandView::Shared(root))
        };
        assert_eq!(
            reading(&machine_literal(UInt64, 5)),
            machine_literal(Int64, 5)
        );
        let x = machine_variable(UInt32, Variable(1_018_041));
        let y = machine_variable(Int32, Variable(1_018_042));
        let z = machine_variable(Int64, Variable(1_018_043));
        let u = machine_variable(UInt64, Variable(1_018_044));
        let widened = |encoding, source, operand: &KernelTerm| {
            KernelTerm::machine_cast_shared(encoding, source, UInt64, operand.clone())
        };
        assert_eq!(
            reading(&widened(E::UInt64From32, UInt32, &x)),
            KernelTerm::machine_cast_folded(
                E::Int64FromUInt32,
                UInt32,
                Int64,
                MachineOperandView::Shared(&x)
            ),
        );
        assert_eq!(
            reading(&widened(E::UInt64FromInt32, Int32, &y)),
            KernelTerm::machine_cast_folded(
                E::Int64From32,
                Int32,
                Int64,
                MachineOperandView::Shared(&y)
            ),
        );
        assert_eq!(reading(&widened(E::UInt64FromInt64, Int64, &z)), z);
        assert_eq!(reading(&u), u.with_machine_observation_type(Int64));
    }

    /// Golden answers of the written `logical_machine_binary`: two literals
    /// fold, any other pair keeps the written operation, and a 32-bit literal
    /// operand is respelled in the operator's format.
    #[test]
    fn logical_operators_keep_the_written_answers() {
        use crate::kernel::test_terms::{machine_literal, machine_variable};
        use MachineBinaryOp as Op;
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let logical = |format, op, left: &KernelTerm, right: &KernelTerm| {
            KernelTerm::logical_machine_binary(
                format,
                op,
                [left, right].map(MachineOperandView::Shared),
            )
        };
        let x = machine_variable(Int32, Variable(1_018_051));
        let w = machine_variable(Int64, Variable(1_018_052));
        let v = machine_variable(UInt64, Variable(1_018_053));
        assert_eq!(
            logical(
                Int32,
                Op::Add,
                &machine_literal(Int32, 3),
                &machine_literal(Int32, 4)
            ),
            machine_literal(Int32, 7),
        );
        assert_eq!(
            logical(
                UInt32,
                Op::Add,
                &machine_literal(UInt32, u128::from(u32::MAX)),
                &machine_literal(UInt32, 1)
            ),
            machine_literal(UInt32, 0),
        );
        assert_eq!(
            logical(Int32, Op::Add, &x, &machine_literal(Int32, 0)),
            KernelTerm::machine_binary_shared(
                Int32,
                Op::Add,
                [x.clone(), machine_literal(Int32, 0)]
            ),
        );
        assert_eq!(
            logical(Int32, Op::Multiply, &x, &machine_literal(UInt32, 5)),
            KernelTerm::machine_binary_shared(
                Int32,
                Op::Multiply,
                [x.clone(), machine_literal(Int32, 5)],
            ),
        );
        assert_eq!(
            logical(Int64, Op::Subtract, &w, &w),
            KernelTerm::machine_binary_shared(Int64, Op::Subtract, [w.clone(), w.clone()]),
        );
        assert_eq!(
            logical(UInt64, Op::BitwiseAnd, &v, &machine_literal(UInt64, 7)),
            KernelTerm::machine_binary_shared(
                UInt64,
                Op::BitwiseAnd,
                [v.clone(), machine_literal(UInt64, 7)],
            ),
        );
    }

    #[test]
    fn unsigned_word_folds_cancel_equal_offsets_and_combine_nested_masks() {
        use crate::kernel::test_terms::{uint64_literal as c, uint64_var};
        use MachineBinaryOp::*;
        use MachineIntegerType::UInt64;
        let _session = crate::kernel::VerificationSession::enter();
        let x = uint64_var(Variable(1_018_013));
        let fold = |op, a: &KernelTerm, b: &KernelTerm| fold_binary(UInt64, op, a, b);
        let raw = |op, a: &KernelTerm, b: &KernelTerm| {
            KernelTerm::machine_binary_shared(UInt64, op, [a.clone(), b.clone()])
        };
        for (inner, outer) in [(Add, Subtract), (Subtract, Add)] {
            let shifted = raw(inner, &x, &c(3));
            assert_eq!(fold(outer, &shifted, &c(3)), x);
            assert_eq!(fold(outer, &shifted, &c(2)), raw(outer, &shifted, &c(2)));
        }
        for masked in [raw(BitwiseAnd, &x, &c(6)), raw(BitwiseAnd, &c(6), &x)] {
            assert_eq!(fold(BitwiseAnd, &masked, &c(3)), raw(BitwiseAnd, &x, &c(2)));
            assert_eq!(fold(BitwiseOr, &masked, &c(7)), c(7));
        }
        let tagged = raw(BitwiseOr, &x, &c(6));
        assert_eq!(
            fold(BitwiseAnd, &tagged, &c(3)),
            raw(BitwiseOr, &raw(BitwiseAnd, &x, &c(3)), &c(2))
        );
    }
}
