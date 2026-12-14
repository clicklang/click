//! Ordinary propositions for arithmetic domains. Construction reads only the
//! operation's explicit operands; deciding these propositions is separate.
use super::*;

impl StoredConditionTerm {
    /// The two ordinary equalities describing the exceptional signed quotient
    /// or remainder pair. C promotes narrow operands before reaching this helper.
    #[cfg(test)]
    pub(crate) fn signed_division_exception_tests(
        format: MachineIntegerType,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> [crate::kernel::StoredConditionTerm; 2] {
        Self::signed_division_exception_views(format, left.into(), right.into())
    }

    pub(crate) fn signed_division_exception_views(
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> [StoredConditionTerm; 2] {
        let [minimum, minus_one] = signed_division_exception_constants(format);
        [(left, &minimum), (right, &minus_one)].map(|(operand, constant)| {
            Self::machine_compare_views(format, CompareRelation::Equal, [operand, constant.into()])
        })
    }
}

fn signed_division_exception_constants(format: MachineIntegerType) -> [OldMachineTerm; 2] {
    let (minimum, minus_one) = match format {
        MachineIntegerType::Int8 | MachineIntegerType::Int16 => {
            let bits = format.format().bits();
            (
                OldMachineTerm::narrow_constant(format, 1 << (bits - 1)),
                OldMachineTerm::narrow_constant(format, (1 << bits) - 1),
            )
        }
        MachineIntegerType::Int32 => (
            OldMachineTerm::constant(i32::MIN as u32),
            OldMachineTerm::constant(u32::MAX),
        ),
        MachineIntegerType::Int64 => (
            OldMachineTerm::int64_constant(i64::MIN),
            OldMachineTerm::int64_constant(-1),
        ),
        _ => unreachable!("unsupported signed division format"),
    };
    [minimum, minus_one]
}

impl Proposition {
    #[cfg(test)]
    pub(crate) fn signed_division_exclusion(
        format: MachineIntegerType,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        let [minimum, minus_one] =
            StoredConditionTerm::signed_division_exception_tests(format, left, right);
        Self::Or(
            Box::new(Self::condition_is(minimum, false)),
            Box::new(Self::condition_is(minus_one, false)),
        )
    }

    /// The same exclusion over retained operands; constructing a domain never
    /// materializes the arithmetic prefixes it constrains.
    pub(crate) fn signed_division_exclusion_views(
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        let [minimum, minus_one] = signed_division_exception_constants(format);
        let [minimum, minus_one] =
            [(left, &minimum), (right, &minus_one)].map(|(operand, constant)| {
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    format,
                    CompareRelation::Equal,
                    [operand, constant.into()],
                )
            });
        Self::Or(
            Box::new(Self::condition_is(minimum, false)),
            Box::new(Self::condition_is(minus_one, false)),
        )
    }

    #[cfg(test)]
    pub(crate) fn signed_division_defined(
        format: MachineIntegerType,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        let zero = match format {
            MachineIntegerType::Int32 => OldMachineTerm::constant(0),
            MachineIntegerType::Int64 => OldMachineTerm::int64_constant(0),
            _ => unreachable!("native signed division uses int32 or int64"),
        };
        Self::And(
            Box::new(Self::condition_is(
                StoredConditionTerm::machine_compare(
                    format,
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(right),
                        crate::kernel::MachineOperandView::Old(&zero),
                    ],
                ),
                false,
            )),
            Box::new(Self::signed_division_exclusion(format, left, right)),
        )
    }
}

impl Proposition {
    /// The complete representability domain of exact signed arithmetic.
    /// Mathematical arithmetic is total, so these bounds introduce no debt
    /// for the machine operation whose definedness they describe.
    pub(crate) fn arithmetic_result_range(format: MachineIntegerType, exact: IntegerTerm) -> Self {
        // An identity such as x + 0 can leave the exact result as one machine
        // observation. Its type already guarantees this range. Inspect only
        // the root type, never its operand or any facts; ordinary written
        // comparisons and the machine operation itself remain structural.
        if let IntegerTerm::Machine(value) = &exact
            && format.format().contains(value.ty().format())
        {
            return Self::condition_is(StoredConditionTerm::constant(true), true);
        }
        let [upper, lower] =
            crate::kernel::machine_integer::definedness::ordinary_bounds(format, exact);
        Self::And(Box::new(upper), Box::new(lower))
    }

    #[cfg(test)]
    pub(crate) fn signed_arithmetic_domain(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        Self::signed_arithmetic_domain_views(
            format,
            op,
            MachineOperandView::Old(left),
            MachineOperandView::Old(right),
        )
    }

    pub(crate) fn signed_arithmetic_domain_views(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Self {
        // A signed operation can retain an unsigned literal carrier after
        // a bit-preserving rewrite. Interpret its bits for this domain only;
        // changing the carrier itself would alter structural proof identity.
        let observe = |operand: MachineOperandView<'_>| {
            if format == MachineIntegerType::Int64
                && let Some((crate::kernel::MachineIntegerType::UInt64, bits)) =
                    operand.written_literal_bits()
            {
                return IntegerTerm::constant(i128::from(constant_u64(bits) as i64).into());
            }
            operand.observe(format).expect("arithmetic operand")
        };
        let a = observe(left);
        let b = observe(right);
        let exact = match op {
            MachineBinaryOp::Add => IntegerTerm::add(a, b),
            MachineBinaryOp::Subtract => IntegerTerm::subtract(a, b),
            MachineBinaryOp::Multiply => IntegerTerm::multiply(a, b),
            _ => unreachable!("ring arithmetic"),
        };
        Self::arithmetic_result_range(format, exact)
    }

    /// Conjoin an operation's domain once, discarding literal truths only.
    /// Symbolic conditions belong to ordinary obligation discharge. Running
    /// even the empty-context proof checker here repeatedly normalizes growing
    /// operand trees while the evaluator is only trying to construct a debt.
    pub(crate) fn arithmetic_domain(parts: impl IntoIterator<Item = Self>) -> Option<Self> {
        fn retain(part: Proposition) -> Option<Proposition> {
            crate::instrumentation::record_deterministic_work(1);
            match part {
                part if part
                    .literal_condition()
                    .is_some_and(|(actual, expected)| actual == expected) =>
                {
                    None
                }
                Proposition::And(left, right) => match (retain(*left), retain(*right)) {
                    (Some(left), Some(right)) => {
                        Some(Proposition::And(Box::new(left), Box::new(right)))
                    }
                    (left, right) => left.or(right),
                },
                Proposition::Or(left, right) => match (retain(*left), retain(*right)) {
                    (Some(left), Some(right)) => {
                        Some(Proposition::Or(Box::new(left), Box::new(right)))
                    }
                    _ => None,
                },
                part => Some(part),
            }
        }
        parts
            .into_iter()
            .filter_map(retain)
            .reduce(|left, right| Self::And(Box::new(left), Box::new(right)))
    }
}

impl StoredConditionTerm {
    /// A total representability comparison. The enclosing shift domain checks
    /// the original count; masking here makes the bound itself well-defined
    /// even when that original count is invalid.
    pub(crate) fn signed_shift_result_fits_views(
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        count: MachineOperandView<'_>,
        unsigned_count: bool,
    ) -> StoredConditionTerm {
        if matches!(left.written_literal_bits(), Some((_, 0))) {
            return StoredConditionTerm::constant(true);
        }
        let (comparison_format, bound) = Self::signed_shift_bound(format, count, unsigned_count);
        if unsigned_count {
            // The masked count has the count's unsigned interpretation. The
            // positive maximum shifts identically in either interpretation.
            let left = left.observe(format).expect("signed shift operand");
            let bound = MachineOperandView::Shared(&bound)
                .observe(comparison_format)
                .expect("unsigned shift bound");
            return crate::kernel::IntegerComparisonOperator::LessEqual.condition(left, bound);
        }
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            format,
            CompareRelation::LessEqual,
            [left, MachineOperandView::Shared(&bound)],
        )
    }

    pub(in crate::kernel) fn signed_shift_bound(
        format: MachineIntegerType,
        count: MachineOperandView<'_>,
        unsigned_count: bool,
    ) -> (MachineIntegerType, KernelTerm) {
        let comparison_format = match (format, unsigned_count) {
            (MachineIntegerType::Int32, true) => MachineIntegerType::UInt32,
            (MachineIntegerType::Int64, true) => MachineIntegerType::UInt64,
            _ => format,
        };
        let constant = |n: u64| {
            KernelTerm::retained_native_machine_operand(
                comparison_format,
                &crate::kernel::machine_integer::range::constant_word(comparison_format, &n.into())
                    .expect("shift bound fits"),
            )
        };
        let operation = |op, left: KernelTerm, right: KernelTerm| {
            if let (Some(a), Some(b)) = (
                left.machine_constant_reading(),
                right.machine_constant_reading(),
            ) {
                if comparison_format.format().bits() == 32 {
                    KernelTerm::checked_word32_literal_binary(
                        comparison_format,
                        op,
                        (&left, a),
                        (&right, b),
                    )
                } else {
                    KernelTerm::checked_wide_literal_binary(
                        comparison_format,
                        op,
                        (&left, a),
                        (&right, b),
                    )
                }
            } else {
                crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
                    comparison_format,
                    op,
                    left,
                    right,
                )
            }
        };
        let bits = format.format().bits();
        let masked = operation(
            MachineBinaryOp::BitwiseAnd,
            KernelTerm::retained_machine_operand(comparison_format, count),
            constant(u64::from(bits - 1)),
        );
        let bound = operation(
            MachineBinaryOp::ShiftRight,
            constant(if bits == 32 {
                i32::MAX as u64
            } else {
                i64::MAX as u64
            }),
            masked,
        );
        (comparison_format, bound)
    }

    /// The signed left shift `left << count` at `format` keeps its value:
    /// `left <= MAX >> (count & (bits - 1))`, read as the count is written.
    pub(crate) fn signed_shift_result_fits(
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        count: MachineOperandView<'_>,
        unsigned_count: bool,
    ) -> StoredConditionTerm {
        if matches!(left.written_literal_bits(), Some((_, 0))) {
            return StoredConditionTerm::constant(true);
        }
        if unsigned_count {
            return Self::signed_shift_result_fits_views(format, left, count, true);
        }
        let constant = |n: u64| KernelTerm::machine_word(format, u128::from(n));
        let bits = format.format().bits();
        let mask = constant((bits - 1).into());
        let masked = KernelTerm::machine_binary_folded(
            format,
            MachineBinaryOp::BitwiseAnd,
            [count, MachineOperandView::Shared(&mask)],
        );
        let maximum = constant(if bits == 32 {
            i32::MAX as u64
        } else {
            i64::MAX as u64
        });
        let bound = KernelTerm::machine_binary_folded(
            format,
            MachineBinaryOp::ShiftRight,
            [
                MachineOperandView::Shared(&maximum),
                MachineOperandView::Shared(&masked),
            ],
        );
        let bound = MachineOperandView::Shared(&bound);
        if bits == 32 {
            StoredConditionTerm::word32_compare_views(
                format,
                CompareRelation::LessEqual,
                [left, bound],
            )
        } else {
            StoredConditionTerm::signed_word64_order_views(CompareRelation::LessEqual, left, bound)
        }
    }
}

#[cfg(test)]
mod construction_tests {
    use super::*;

    #[test]
    fn domain_construction_retains_symbolic_truths_for_obligation_discharge() {
        let value = IntegerTerm::from_machine(
            MachineIntegerType::Int64,
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(987000))),
        )
        .unwrap();
        // An already written symbolic bound stays a proposition. The domain
        // builder's root-type rule below does not fold ordinary comparisons.
        let domain = Proposition::And(
            Box::new(Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .condition(value.clone(), IntegerTerm::constant_i64(i64::MAX)),
                true,
            )),
            Box::new(Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .condition(value, IntegerTerm::constant_i64(i64::MIN)),
                true,
            )),
        );
        // A machine value fits its type, but proving that is not construction.
        let (retained, work) = crate::instrumentation::measure_deterministic_work(|| {
            Proposition::arithmetic_domain([domain.clone()])
        });
        assert_eq!(retained, Some(domain));
        assert_eq!(
            work, 3,
            "only the conjunction and its two conditions are visited"
        );
        assert_eq!(
            Proposition::arithmetic_domain([
                Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true),
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(false),
                    false
                ),
            ]),
            None
        );
        let falsehood =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true);
        assert_eq!(
            Proposition::arithmetic_domain([falsehood.clone()]),
            Some(falsehood)
        );
    }

    #[test]
    fn an_exact_machine_value_needs_a_range_only_for_a_noncontaining_type() {
        use MachineIntegerType as Ty;
        for (source, destination, fits) in [
            (Ty::Int32, Ty::Int32, true),
            (Ty::Int8, Ty::Int32, true),
            (Ty::UInt32, Ty::Int64, true),
            (Ty::Int32, Ty::Int8, false),
            (Ty::UInt32, Ty::Int32, false),
            (Ty::Int32, Ty::UInt32, false),
        ] {
            let value = IntegerTerm::from_machine(
                source,
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(987001))),
            )
            .unwrap();
            let range = Proposition::arithmetic_result_range(destination, value);
            assert_eq!(range.literal_condition() == Some((true, true)), fits);
            if !fits {
                let Proposition::And(upper, lower) = range else {
                    panic!("expected both range bounds");
                };
                for bound in [upper, lower] {
                    let Proposition::ConditionIs(condition, true) = *bound else {
                        panic!("expected an asserted Integer comparison");
                    };
                    assert!(!condition.root().unwrap().has_cached_native_argument());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_domains_read_unsigned_literal_bits_without_rewriting_the_carrier() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType::{Int64, UInt64};
        for bits in [0, 1, 7, i64::MAX as u64, 1u64 << 63, u64::MAX - 6, u64::MAX] {
            let raw = OldMachineTerm::uint64_constant(bits);
            let root = KernelTermImport::default().machine(Int64, &raw);
            let signed = OldMachineTerm::int64_constant(bits as i64);
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
            ] {
                for swapped in [false, true] {
                    let other = OldMachineTerm::var(Variable(1_990_000));
                    let (left, right) = if swapped {
                        (
                            MachineOperandView::Old(&other),
                            MachineOperandView::Shared(&root),
                        )
                    } else {
                        (
                            MachineOperandView::Shared(&root),
                            MachineOperandView::Old(&other),
                        )
                    };
                    let expected = if swapped {
                        Proposition::signed_arithmetic_domain(Int64, op, &other, &signed)
                    } else {
                        Proposition::signed_arithmetic_domain(Int64, op, &signed, &other)
                    };
                    assert_eq!(
                        Proposition::signed_arithmetic_domain_views(Int64, op, left, right),
                        expected
                    );
                }
            }
            assert_eq!(KernelTermExport::machine(&root).unwrap(), raw);
            assert_eq!(
                root.with_machine_observation_type(UInt64).node(),
                root.node()
            );
        }
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/primitives/arithmetic_domains/literal_readings.rs");
    }
}
