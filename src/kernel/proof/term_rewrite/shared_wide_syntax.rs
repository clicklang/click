//! Fact-free checking readings of wide arithmetic. Stored syntax is unchanged.
use super::shared_comparison::binary;
use super::*;

thread_local! {
    static READINGS: std::cell::RefCell<HashMap<u64, KernelTerm>> = Default::default();
    static BINARIES: std::cell::RefCell<HashMap<(MachineIntegerType, MachineBinaryOp, u64, u64), KernelTerm>> = Default::default();
}
pub(super) fn clear() {
    READINGS.with(|cache| cache.borrow_mut().clear());
    BINARIES.with(|cache| cache.borrow_mut().clear());
}

impl TermRewrite<'_> {
    /// Iterative, session-memoized syntax work. Casts and non-wide nodes remain
    /// explicit boundaries; their fact-dependent readings belong to the caller.
    pub(in crate::kernel) fn checking_wide_syntax(root: &KernelTerm) -> KernelTerm {
        let get =
            |term: &KernelTerm| READINGS.with(|cache| cache.borrow().get(&term.id()).cloned());
        let mut pending = vec![(root.clone(), false)];
        while let Some((term, finish)) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return root.clone();
            }
            if get(&term).is_some() {
                continue;
            }
            let children = match term.node() {
                KernelTermNode::MachineBinary {
                    format: MachineIntegerType::Int64 | MachineIntegerType::UInt64,
                    arguments,
                    ..
                } => arguments.to_vec(),
                KernelTermNode::MachineUnary {
                    format: MachineIntegerType::Int64 | MachineIntegerType::UInt64,
                    operand,
                    ..
                } => vec![operand.clone()],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, true));
                pending.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let result = match term.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } if format.format().bits() == 64 => binary_read(
                    *format,
                    *operator,
                    get(&arguments[0]).unwrap(),
                    get(&arguments[1]).unwrap(),
                ),
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } if format.format().bits() == 64 => {
                    let operand = get(operand).unwrap();
                    if let Some(bits) = operand
                        .machine_literal()
                        .and_then(|v| v.complement_at(*format))
                    {
                        KernelTerm::machine_word(*format, bits)
                    } else {
                        KernelTerm::machine_unary_shared(*format, *operator, operand)
                    }
                }
                _ => term.clone(),
            };
            let result = result.with_machine_observation_type(
                MachineIntegerType::from_program_type(match term.ty() {
                    KernelType::Program(ty) => *ty,
                    _ => unreachable!("machine operand"),
                })
                .expect("machine operand type"),
            );
            READINGS.with(|cache| cache.borrow_mut().insert(term.id(), result));
        }
        get(root).unwrap()
    }
}

fn wide(term: &KernelTerm) -> Option<u64> {
    MachineOperandView::Shared(term).uint64_constant()
}
fn word(value: u64) -> KernelTerm {
    KernelTerm::machine_word(MachineIntegerType::UInt64, u128::from(value))
}
fn binary_read(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let key = (format, op, left.id(), right.id());
    if let Some(result) = BINARIES.with(|cache| cache.borrow().get(&key).cloned()) {
        return result;
    }
    if crate::instrumentation::deadline_exceeded_with_work(1) {
        return KernelTerm::machine_binary_shared(format, op, [left, right]);
    }
    let result = binary_uncached(format, op, left, right);
    if !crate::instrumentation::deadline_exceeded_with_work(0) {
        BINARIES.with(|cache| cache.borrow_mut().insert(key, result.clone()));
    }
    result
}
fn binary_uncached(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    use MachineBinaryOp as O;
    use MachineIntegerType as T;
    let raw = |left, right| KernelTerm::machine_binary_shared(format, op, [left, right]);
    if let (Some(a), Some(b)) = (
        MachineOperandView::Shared(&left).written_literal(),
        MachineOperandView::Shared(&right).written_literal(),
    ) {
        return KernelTerm::checked_wide_literal_binary(format, op, (&left, &a), (&right, &b));
    }
    // Preserve the native constructor's atomic-only unsigned subtraction rule.
    if op == O::Subtract
        && left == right
        && (format == T::Int64 || MachineOperandView::Shared(&left).variable().is_some())
    {
        return KernelTerm::machine_word(format, 0);
    }
    if op == O::Multiply {
        let number = |term: &KernelTerm| {
            MachineOperandView::Shared(term)
                .written_literal()
                .and_then(|v| v.constant_at(format))
                .and_then(|v| v.to_i128())
        };
        if number(&left) == Some(1) {
            return right;
        }
        if number(&right) == Some(1) {
            return left;
        }
        if number(&left) == Some(0) || number(&right) == Some(0) {
            return KernelTerm::machine_word(format, 0);
        }
    }
    if format != T::UInt64 {
        return raw(left, right);
    }
    match op {
        O::Add | O::Subtract => {
            if wide(&right) == Some(0) {
                return left;
            }
            if op == O::Add && wide(&left) == Some(0) {
                return right;
            }
            let inverse = if op == O::Add { O::Subtract } else { O::Add };
            if let Some([base, taken]) = binary(&left, format, inverse)
                && wide(&right).is_some()
                && wide(&right) == wide(taken)
            {
                return base.clone();
            }
        }
        O::BitwiseAnd => {
            if wide(&left) == Some(0) || wide(&right) == Some(0) {
                return word(0);
            }
            if let Some(mask) = wide(&right) {
                for inner_op in [O::BitwiseAnd, O::BitwiseOr] {
                    if let Some([a, b]) = binary(&left, format, inner_op) {
                        let selected = match (wide(a), wide(b)) {
                            (None, Some(c)) => Some((a, c)),
                            (Some(c), None) => Some((b, c)),
                            _ => None,
                        };
                        if let Some((base, c)) = selected {
                            if inner_op == O::BitwiseAnd {
                                return binary_read(format, op, base.clone(), word(c & mask));
                            }
                            let masked =
                                binary_read(format, O::BitwiseAnd, base.clone(), word(mask));
                            return binary_read(format, O::BitwiseOr, masked, word(c & mask));
                        }
                    }
                }
            }
        }
        O::BitwiseOr => {
            if let Some(c) = wide(&right)
                && let Some([a, b]) = binary(&left, format, O::BitwiseAnd)
                && let Some(mask) = wide(a).or_else(|| wide(b))
                && mask & !c == 0
            {
                return word(c);
            }
            if wide(&left) == Some(0) {
                return right;
            }
            if wide(&right) == Some(0) {
                return left;
            }
        }
        _ => {}
    }
    raw(left, right)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_checking_syntax_preserves_native_constructor_readings() {
        let _session = VerificationSession::enter();
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let context = PureFactContext::new();
            let ty = KernelType::Program(format.program_type());
            let x = KernelTerm::variable(ty.clone(), Variable(989601));
            let y = KernelTerm::variable(ty, Variable(989602));
            let literal = |v: u128| KernelTerm::machine_word(format, v);
            let binary = |op, a: KernelTerm, b: KernelTerm| {
                KernelTerm::machine_binary_shared(format, op, [a, b])
            };
            let zero = literal(0);
            let one = literal(1);
            let three = literal(3);
            let seven = literal(7);
            let mut inputs = vec![
                x.clone(),
                y.clone(),
                zero.clone(),
                one.clone(),
                three.clone(),
                seven,
            ];
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
            ] {
                inputs.push(binary(op, x.clone(), three.clone()));
                inputs.push(binary(op, three.clone(), x.clone()));
            }
            for op in [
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
            ] {
                for left in &inputs {
                    for right in &inputs {
                        let root = binary(op, left.clone(), right.clone());
                        let expected = context.simplify_machine_operand_under_assumptions(
                            MachineOperandView::Shared(&root),
                            format,
                        );
                        let exports = KernelTermExport::machine_export_count();
                        let actual = TermRewrite::checking_wide_syntax(&root);
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                        assert_eq!(
                            Some(&actual),
                            expected.shared_operand(),
                            "{format:?} {op:?}: {left:?}, {right:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn wide_checking_keeps_the_spelling_of_mixed_literals_and_shift_counts() {
        use MachineBinaryOp as Op;
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let cases = [
            (Ty::UInt64, i64::MAX as u128, Ty::Int32, 1),
            (
                Ty::Int64,
                i64::MIN as u64 as u128,
                Ty::UInt64,
                u64::MAX as u128,
            ),
            (Ty::UInt64, 7, Ty::UInt32, 64),
            (Ty::Int8, 5, Ty::UInt64, 1),
            (Ty::UInt64, 0, Ty::UInt128, 1 << 90),
            (Ty::Int16, 9, Ty::Int16, 9),
        ];
        for format in [Ty::Int64, Ty::UInt64] {
            for (left_format, left_bits, right_format, right_bits) in cases {
                let left = KernelTerm::machine_word(left_format, left_bits);
                let right = KernelTerm::machine_word(right_format, right_bits);
                let word = |bits: u64| KernelTerm::machine_word(format, u128::from(bits));
                let high = 1u64 << 63;
                for op in [
                    Op::Add,
                    Op::Subtract,
                    Op::Multiply,
                    Op::Divide,
                    Op::Remainder,
                    Op::ShiftLeft,
                    Op::ShiftRight,
                    Op::BitwiseAnd,
                    Op::BitwiseOr,
                    Op::BitwiseXor,
                ] {
                    let root = KernelTerm::machine_binary_shared(
                        format,
                        op,
                        [
                            left.with_machine_observation_type(format),
                            right.with_machine_observation_type(if op.is_shift() {
                                right_format
                            } else {
                                format
                            }),
                        ],
                    );
                    let exports = KernelTermExport::machine_export_count();
                    let result = TermRewrite::checking_wide_syntax(&root);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    // A mixed pair keeps its written operands, except for these folds
                    // and the signed spelling of an overflowing operation.
                    let expected = match (format, left_format, right_format, op) {
                        (_, Ty::UInt64, Ty::Int32, Op::ShiftRight) => word((high - 1) >> 1),
                        (Ty::UInt64, Ty::UInt64, Ty::Int32, Op::ShiftLeft) => word(u64::MAX - 1),
                        (Ty::Int64, Ty::UInt64, Ty::Int32, Op::ShiftLeft) => {
                            KernelTerm::machine_binary_shared(
                                format,
                                op,
                                [word(high - 1), right.clone()],
                            )
                        }
                        (
                            Ty::Int64,
                            Ty::Int64,
                            Ty::UInt64,
                            Op::Add | Op::Multiply | Op::Divide | Op::Remainder,
                        ) => KernelTerm::machine_binary_shared(
                            format,
                            op,
                            [word(high), word(u64::MAX)],
                        ),
                        (Ty::Int64, Ty::Int64, Ty::UInt64, Op::Subtract) => word(high + 1),
                        (Ty::Int64, Ty::Int64, Ty::UInt64, Op::BitwiseAnd) => word(high),
                        (Ty::Int64, Ty::Int64, Ty::UInt64, Op::BitwiseOr) => word(u64::MAX),
                        (Ty::Int64, Ty::Int64, Ty::UInt64, Op::BitwiseXor) => word(high - 1),
                        (_, Ty::Int8, Ty::UInt64, Op::Multiply) => {
                            left.with_machine_observation_type(format)
                        }
                        (_, Ty::UInt64, Ty::UInt128, Op::Multiply)
                        | (Ty::UInt64, Ty::UInt64, Ty::UInt128, Op::BitwiseAnd)
                        | (Ty::Int64, Ty::Int16, Ty::Int16, Op::Subtract) => word(0),
                        (Ty::UInt64, Ty::UInt64, Ty::UInt128, Op::Add | Op::BitwiseOr) => {
                            right.with_machine_observation_type(format)
                        }
                        _ => root.clone(),
                    };
                    assert_eq!(result, expected, "{format:?} {op:?}: {left:?}, {right:?}");
                    if op.is_shift()
                        && let KernelTermNode::MachineBinary { arguments, .. } = result.node()
                    {
                        assert_eq!(arguments[1].ty(), right.ty());
                    }
                }
            }
        }
    }

    #[test]
    fn wide_checking_unary_readings_preserve_observation_signedness() {
        let _session = VerificationSession::enter();
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            for observed in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
                for value in [
                    KernelTerm::variable(
                        KernelType::Program(format.program_type()),
                        Variable(989612),
                    ),
                    KernelTerm::machine_word(MachineIntegerType::Int64, 0),
                    KernelTerm::machine_word(MachineIntegerType::UInt64, 1),
                ] {
                    let root = KernelTerm::machine_unary_shared(
                        format,
                        MachineUnaryOp::BitwiseNot,
                        value.with_machine_observation_type(format),
                    )
                    .with_machine_observation_type(observed);
                    let expected = PureFactContext::new()
                        .simplify_machine_operand_under_assumptions(
                            MachineOperandView::Shared(&root),
                            observed,
                        );
                    let exports = KernelTermExport::machine_export_count();
                    assert_eq!(
                        Some(&TermRewrite::checking_wide_syntax(&root)),
                        expected.shared_operand()
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn wide_checking_masks_decide_without_exporting_the_shared_tree() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let x = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(989611));
        let raw = |op, a, b| KernelTerm::machine_binary_shared(format, op, [a, b]);
        let masked = raw(MachineBinaryOp::BitwiseAnd, x.clone(), word(1));
        let tagged = raw(MachineBinaryOp::BitwiseOr, masked, word(3));
        let cleared = raw(MachineBinaryOp::BitwiseAnd, tagged, word(!3));
        let observed =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, cleared).unwrap());
        let exports = KernelTermExport::machine_export_count();
        for (value, expected) in [(0, true), (1, false)] {
            let goal = crate::kernel::IntegerComparisonOperator::Equal
                .condition(observed.clone(), IntegerTerm::constant_i64(value));
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(goal.producer_view()),
                Some(expected)
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
