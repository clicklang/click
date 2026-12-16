//! Overflow conditions retain their written format and numeric operands.
use super::*;
impl KernelMachineLiteral {
    pub(in crate::kernel) fn overflows(
        &self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        right: &Self,
    ) -> Option<bool> {
        use MachineIntegerType as Ty;
        use OverflowOperation as Op;
        if let Some(arithmetic) =
            crate::kernel::machine_integer::Operation::from_overflow(operation)
        {
            if format == Ty::Int32 && operation == Op::Subtract && right.word32() == Some(0) {
                return Some(false);
            }
            if format == Ty::Int32 {
                use crate::kernel::machine_integer::Operation;
                let a = self.word32()? as i32;
                let b = right.word32()? as i32;
                return Some(match arithmetic {
                    Operation::Add => a.overflowing_add(b).1,
                    Operation::Subtract => a.overflowing_sub(b).1,
                    Operation::Multiply => a.overflowing_mul(b).1,
                });
            }
            // Signed 64-bit arithmetic also accepts an unsigned literal's bits.
            let (a, b) = if format == Ty::Int64 {
                (self.signed64()?.into(), right.signed64()?.into())
            } else {
                (
                    self.constant_at(format)?.to_integer(),
                    right.constant_at(format)?.to_integer(),
                )
            };
            return Some(arithmetic.overflows(format, a, b));
        }
        match (format, operation) {
            (Ty::Int32, Op::Divide) => {
                Some((self.word32()?, right.word32()?) == (i32::MIN as u32, u32::MAX))
            }
            (Ty::Int64, Op::Divide) => {
                Some(self.signed64()?.checked_div(right.signed64()?).is_none())
            }
            (Ty::Int32, Op::ShiftLeft) => {
                crate::kernel::primitives::term_operations::signed_shift_left_overflows_const(
                    self.word32()?,
                    right.word32()?,
                )
            }
            (Ty::Int64, Op::ShiftLeft) => Some(
                MachineBinaryOp::ShiftLeft
                    .evaluate_int64(self.signed64()?, i64::from(right.shift_count()?))
                    .is_none(),
            ),
            _ => None,
        }
    }
}
impl KernelTerm {
    pub(crate) fn boolean_overflow_raw(
        format: MachineIntegerType,
        operation: OverflowOperation,
        arguments: [Self; 2],
    ) -> Self {
        Self::intern(
            KernelType::Bool,
            KernelTermNode::BoolOverflow {
                format,
                operation,
                arguments,
            },
        )
    }
    pub(crate) fn boolean_overflow(
        format: MachineIntegerType,
        operation: OverflowOperation,
        mut arguments: [Self; 2],
    ) -> Self {
        let literals = arguments.each_ref().map(Self::machine_literal);
        if let [Some(left), Some(right)] = &literals {
            if let Some(value) = left.overflows(format, operation, right) {
                return Self::boolean_literal(value);
            }
            let operands = [left, right].map(|literal| literal.guard_operand(format));
            return Self::boolean_overflow_raw(format, operation, operands);
        }
        if format.format().bits() == 32 {
            for (argument, literal) in arguments.iter_mut().zip(literals) {
                if let Some(value) = literal {
                    *argument = value.guard_operand(format);
                }
            }
        }
        let views = arguments.each_ref().map(MachineOperandView::Shared);
        let no_overflow = match (format, operation) {
            (MachineIntegerType::Int32, OverflowOperation::Subtract) => {
                views[1].word32_constant() == Some(0)
            }
            (MachineIntegerType::Int64, OverflowOperation::Add) => {
                crate::kernel::primitives::int64_add_interval_fits(
                    views[0].int64_width_interval(),
                    views[1].int64_width_interval(),
                )
            }
            (MachineIntegerType::Int64, OverflowOperation::Subtract) => {
                crate::kernel::primitives::int64_subtract_interval_fits(
                    views[0].int64_width_interval(),
                    views[1].int64_width_interval(),
                )
            }
            _ => false,
        };
        if no_overflow {
            Self::boolean_literal(false)
        } else {
            Self::boolean_overflow_raw(format, operation, arguments)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as terms;
    #[test]
    fn boolean_arguments_keep_written_overflow_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let word = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999200));
        for left in [word, KernelTerm::int32_literal(i32::MAX as u32)] {
            let root = KernelTerm::boolean_overflow_raw(
                format,
                OverflowOperation::Add,
                [left, KernelTerm::int32_literal(1)],
            );
            let argument = KernelTermExport::default().argument(&root).unwrap();
            let crate::kernel::program_argument!(ProgramValue::Bool(word)) = argument else {
                panic!("expected the written overflow predicate as a Boolean word");
            };
            assert_eq!(
                word.cast_operand().map(|(_, condition)| condition),
                Some(&root)
            );
        }
    }

    fn operations() -> [OverflowOperation; 5] {
        use OverflowOperation::*;
        [Add, Subtract, Multiply, Divide, ShiftLeft]
    }
    #[test]
    fn overflow_keeps_written_inputs_and_folds_format_endpoints() {
        use OverflowOperation::*;
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            let signed = format.format().is_signed();
            let mask = format.format().mask();
            let max = if signed { mask >> 1 } else { mask };
            let min = if signed { max + 1 } else { 0 };
            let literal = |bits| KernelTerm::machine_word(format, bits);
            let variable = terms::machine_variable(format, Variable(999201));
            for operation in operations() {
                for value in [0, 1, 31, 32, 63, 64, min, max, mask] {
                    let right = literal(value);
                    let condition = StoredConditionTerm::written_overflow(
                        format,
                        operation,
                        [&variable, &right].map(MachineOperandView::Shared),
                    );
                    let (ty, op, [a, b]) = condition.producer_view().overflow().unwrap();
                    assert_eq!((ty, op), (format, operation));
                    assert_eq!(a.variable(), Some(&Variable(999201)));
                    assert_eq!(b.written_literal_bits().unwrap().1, value);
                }
            }
            for (op, a, b, truth) in [
                (Add, max, 1, true),
                (Subtract, min, 1, true),
                (Multiply, max, 2, true),
                (Add, min, 1, false),
                (Subtract, max, 1, false),
                (Multiply, max, 1, false),
                (Multiply, min, mask, signed),
            ] {
                assert_eq!(
                    KernelTerm::boolean_overflow(format, op, [literal(a), literal(b)]),
                    KernelTerm::boolean_literal(truth),
                    "{format:?} {op:?}"
                );
            }
        }
    }

    #[test]
    fn signed_division_guards_preserve_each_widths_zero_divisor_rule() {
        let _session = crate::kernel::VerificationSession::enter();
        for (format, left, right, expected) in [
            (
                MachineIntegerType::Int32,
                terms::int32_literal(1),
                terms::int32_literal(0),
                false,
            ),
            (
                MachineIntegerType::Int64,
                terms::int64_literal(1),
                terms::int64_literal(0),
                true,
            ),
            (
                MachineIntegerType::Int32,
                terms::int32_literal(i32::MIN as u32),
                terms::int32_literal(u32::MAX),
                true,
            ),
            (
                MachineIntegerType::Int64,
                terms::int64_literal(i64::MIN),
                terms::int64_literal(-1),
                true,
            ),
        ] {
            let guard = StoredConditionTerm::machine_overflows(
                format,
                OverflowOperation::Divide,
                [
                    crate::kernel::MachineOperandView::Shared(&left),
                    crate::kernel::MachineOperandView::Shared(&right),
                ],
            );
            assert_eq!(guard.producer_view().constant(), Some(expected));
        }
    }

    #[test]
    fn literal_guards_keep_mismatched_widths_and_shift_boundaries() {
        use MachineIntegerType as T;
        use OverflowOperation::*;
        let _session = crate::kernel::VerificationSession::enter();
        for (format, left, right, expected) in [
            (
                T::Int64,
                terms::uint64_literal(i64::MAX as u64),
                terms::int64_literal(1),
                [
                    Some(true),
                    Some(false),
                    Some(false),
                    Some(false),
                    Some(true),
                ],
            ),
            (
                T::Int32,
                terms::uint64_literal(2),
                terms::uint32_literal(0),
                [None, Some(false), None, None, None],
            ),
            (
                T::UInt128,
                terms::int64_literal(-1),
                terms::uint64_literal(u64::MAX),
                [None; 5],
            ),
        ] {
            for (op, truth) in operations().into_iter().zip(expected) {
                let result =
                    KernelTerm::boolean_overflow(format, op, [left.clone(), right.clone()]);
                let view = BooleanOperandView::Shared(&result);
                assert_eq!(view.constant(), truth, "{format:?} {op:?}");
                if truth.is_none() {
                    let (ty, actual, _) = view.overflow().unwrap();
                    assert_eq!((ty, actual), (format, op));
                }
            }
            let eq = KernelTerm::boolean_comparison(format, CompareRelation::Equal, [left, right]);
            assert_eq!(
                BooleanOperandView::Shared(&eq).constant(),
                (format == T::Int64).then_some(false)
            );
        }
        for (format, count, expected) in [
            (T::Int32, 30, Some(false)),
            (T::Int32, 31, Some(true)),
            (T::Int32, 32, None),
            (T::Int64, 63, Some(true)),
            (T::Int64, 64, Some(true)),
        ] {
            let result = KernelTerm::boolean_overflow(
                format,
                ShiftLeft,
                [
                    KernelTerm::machine_word(format, 1),
                    terms::uint32_literal(count),
                ],
            );
            assert_eq!(BooleanOperandView::Shared(&result).constant(), expected);
        }
        let widened = terms::machine_cast_spelled(
            MachineCastSpelling::Int64From32,
            T::Int32,
            T::Int64,
            terms::int32_variable(999202),
        );
        for op in [Add, Subtract] {
            assert_eq!(
                KernelTerm::boolean_overflow(T::Int64, op, [widened.clone(), widened.clone()]),
                KernelTerm::boolean_literal(false)
            );
        }
    }

    #[test]
    fn overflow_conditions_preserve_distinct_substitution_policies() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            for operation in operations() {
                let variable = Variable(999201);
                let word = terms::machine_variable(format, variable);
                let zero = KernelTerm::machine_word(format, 0);
                let source = StoredConditionTerm::written_overflow(
                    format,
                    operation,
                    [&word, &zero].map(MachineOperandView::Shared),
                );
                for nested in [false, true] {
                    let wrap = |atom: KernelTerm| {
                        if nested {
                            KernelTerm::boolean_equal_raw([
                                atom,
                                KernelTerm::boolean_literal(false),
                            ])
                        } else {
                            atom
                        }
                    };
                    let root = wrap(source.kernel_operand());
                    let one = crate::kernel::test_terms::machine_literal(format, 1);
                    let expected = match (operation, format) {
                        (OverflowOperation::Divide, MachineIntegerType::Int64) => {
                            KernelTerm::boolean_literal(true)
                        }
                        (OverflowOperation::Divide | OverflowOperation::ShiftLeft, ty)
                            if !matches!(
                                ty,
                                MachineIntegerType::Int32 | MachineIntegerType::Int64
                            ) =>
                        {
                            KernelTerm::boolean_overflow_raw(
                                format,
                                operation,
                                if ty == MachineIntegerType::UInt32 {
                                    [terms::int32_literal(1), terms::int32_literal(0)]
                                        .map(|root| root.with_machine_observation_type(ty))
                                } else {
                                    [one.clone(), zero.clone()]
                                },
                            )
                        }
                        _ => KernelTerm::boolean_literal(false),
                    };
                    let actual =
                        crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                            &root, variable, &one,
                        )
                        .unwrap();
                    assert_eq!(
                        super::super::written_substitution_result(&actual),
                        super::super::written_substitution_result(&wrap(expected)),
                    );
                    let actual =
                        crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                            &root,
                            variable,
                            &Address::null(),
                        )
                        .unwrap();
                    assert_eq!(
                        super::super::written_substitution_result(&actual),
                        super::super::written_substitution_result(&root),
                    );
                }
            }
        }
    }
    #[test]
    fn overflow_conditions_keep_native_load_authority() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = crate::kernel::SymbolicMemory::new()
            .with_block("overflow-read", 8)
            .with_block("overflow-other", 4);
        let after = before.clone().store(
            crate::kernel::SymbolicMemory::global_pointer("overflow-other"),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let memories = [before, after].map(crate::kernel::intern_memory);
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            for op in operations() {
                let reads = memories.each_ref().map(|memory| {
                    terms::machine_read(
                        format,
                        ProgramPoint::at(memory),
                        crate::kernel::SymbolicMemory::global_pointer("overflow-read"),
                        if format == MachineIntegerType::Int32 {
                            LoadKind::Int32
                        } else {
                            LoadKind::Bits64
                        },
                    )
                });
                let word = terms::machine_variable(format, Variable(999203));
                let roots = reads.each_ref().map(|read| {
                    KernelTerm::boolean_overflow_raw(format, op, [read.clone(), word.clone()])
                });
                let written = StoredConditionTerm::written_overflow(
                    format,
                    op,
                    [&reads[1], &word].map(MachineOperandView::Shared),
                );
                for allowed in [false, true] {
                    let loads =
                        |_: crate::kernel::MachineOperandView<'_>,
                         _: crate::kernel::MachineOperandView<'_>| allowed;
                    assert_eq!(
                        crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                            BooleanOperandView::Shared(&roots[0]),
                            BooleanOperandView::Shared(&roots[1]),
                            &loads
                        ),
                        allowed
                    );
                    assert_eq!(
                        crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                            BooleanOperandView::Shared(&roots[0]),
                            written.producer_view(),
                            &loads
                        ),
                        allowed
                    );
                }
            }
        }
    }
    #[test]
    fn overflow_conditions_pointer_rewrite_keeps_nested_literals_raw() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let operation = OverflowOperation::Add;
        let variable = Variable(999210);
        let pointer = terms::integer_address(&Address::symbolic(variable));
        let zero = terms::uint64_literal(0);
        let source = StoredConditionTerm::written_overflow(
            format,
            operation,
            [&pointer, &zero].map(MachineOperandView::Shared),
        );
        for nested in [false, true] {
            let wrap = |atom: KernelTerm| {
                if nested {
                    KernelTerm::boolean_equal_raw([atom, KernelTerm::boolean_literal(false)])
                } else {
                    atom
                }
            };
            let root = wrap(source.kernel_operand());
            let expected = if nested {
                StoredConditionTerm::written_overflow(
                    format,
                    operation,
                    [&zero, &zero].map(MachineOperandView::Shared),
                )
                .kernel_operand()
            } else {
                source.kernel_operand()
            };
            let actual = crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                &root,
                variable,
                &Address::null(),
            )
            .unwrap();
            assert_eq!(
                super::super::written_substitution_result(&actual),
                super::super::written_substitution_result(&wrap(expected))
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/kernel/primitives/kernel_term/boolean/overflow.rs");
}
