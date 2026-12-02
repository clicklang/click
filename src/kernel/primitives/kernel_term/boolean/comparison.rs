//! Reconstruct the existing native comparison constructors over retained words.
use super::*;

impl KernelMachineLiteral {
    pub(in crate::kernel) fn compare_at(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        right: &Self,
    ) -> Option<bool> {
        if let (Some(a), Some(b)) = (self.constant_at(format), right.constant_at(format)) {
            return Some(a.compare(relation, b));
        }
        // Equality reads either signedness as a 64-bit word.
        if relation == CompareRelation::Equal && format.format().bits() == 64 {
            return Some(self.signed64()? == right.signed64()?);
        }
        None
    }
}

impl KernelTerm {
    pub(crate) fn boolean_comparison_raw(
        format: MachineIntegerType,
        relation: CompareRelation,
        arguments: [Self; 2],
    ) -> Self {
        Self::intern(
            KernelType::Bool,
            KernelTermNode::BoolCompare {
                format,
                relation,
                arguments,
            },
        )
    }

    pub(crate) fn boolean_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        mut arguments: [Self; 2],
    ) -> Self {
        use CompareRelation as R;
        use MachineIntegerType as T;
        let stored_format = match (relation, format) {
            (R::Equal, T::UInt64) => T::Int64,
            (R::Equal, T::UInt128) => T::Int128,
            _ => format,
        };
        let literals = arguments.each_ref().map(Self::machine_literal);
        if let [Some(left), Some(right)] = &literals {
            if let Some(value) = left.compare_at(format, relation, right) {
                return Self::boolean_literal(value);
            }
            // Keep the written carriers when a typed read fails. The raw
            // comparison observes both operands at its stored format.
            arguments = [
                left.guard_operand(stored_format),
                right.guard_operand(stored_format),
            ];
        } else if format.format().bits() == 32 {
            for (argument, literal) in arguments.iter_mut().zip(literals) {
                if let Some(value) = literal {
                    *argument = value.guard_operand(format);
                }
            }
        }
        let views = arguments.each_ref().map(MachineOperandView::Shared);
        if format == T::UInt32
            && relation != R::Equal
            && let Some(bound) = views[1].word32_constant()
        {
            let upper = views[0].unsigned32_upper_bound();
            if let Some(value) = relation.holds_for_unsigned_upper_bound(upper, bound) {
                return Self::boolean_literal(value);
            }
        }
        if format == T::Int64
            && relation != R::Equal
            && let Some(value) = crate::kernel::primitives::int64_signed_order_by_width_views(
                views[0],
                views[1],
                |a, b| relation.holds(a, b),
            )
        {
            return Self::boolean_literal(value);
        }
        if format == T::UInt64 && relation != R::Equal {
            let [left, right] = views.map(|view| view.uint64_constant());
            if relation.proved_by_unsigned_word64_mask(views[0], right) {
                return Self::boolean_literal(true);
            }
            if let Some(value) = relation.unsigned_word64_endpoint(left, right) {
                return Self::boolean_literal(value);
            }
        }
        if relation == R::Equal && format.format().bits() >= 64 {
            if crate::kernel::machine_operand_syntax_cmp(views[0], views[1]).is_eq() {
                return Self::boolean_literal(true);
            }
            if format.format().bits() == 64 {
                for (address, other) in [(views[0], views[1]), (views[1], views[0])] {
                    if other.uint64_constant() == Some(0)
                        && let Some(pointer) = address.integer_address()
                    {
                        return Self::address_equal([
                            pointer.clone(),
                            Address::null().into_shared(),
                        ]);
                    }
                }
                for (word, zero) in [(views[0], &arguments[1]), (views[1], &arguments[0])] {
                    if zero
                        .machine_literal()
                        .and_then(|literal| literal.signed64())
                        != Some(0)
                    {
                        continue;
                    }
                    if let Some((pointer, alignment)) =
                        word.pointer_alignment(MachineOperandView::integer_address)
                    {
                        return Self::word64_pointer_alignment(
                            &pointer.export().expect("written alignment address"),
                            alignment,
                        );
                    }
                }
            }
        }
        Self::boolean_comparison_raw(stored_format, relation, arguments)
    }

    pub(in crate::kernel::primitives) fn word64_pointer_alignment(
        pointer: &Address,
        alignment: u64,
    ) -> Self {
        use MachineIntegerType as T;
        let pointer = Self::numeric_address_term(T::UInt64, pointer, AddressObjectClass::NONE);
        let literal = |format, bits| KernelMachineLiteral::UInt64(bits).guard_operand(format);
        let masked = Self::machine_binary_shared_as(
            T::Int64,
            T::UInt64,
            MachineBinaryOp::BitwiseAnd,
            [pointer, literal(T::UInt64, alignment - 1)],
        );
        Self::boolean_comparison_raw(
            T::Int64,
            CompareRelation::Equal,
            [masked, literal(T::Int64, 0)],
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn narrow_comparisons_fold_only_literals_of_the_written_format() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
        ] {
            let zero = OldMachineTerm::narrow_constant(format, 0);
            let high_bit =
                OldMachineTerm::narrow_constant(format, 1 << (format.format().bits() - 1));
            let compare = |left, right| {
                StoredConditionTerm::machine_compare(format, CompareRelation::LessThan, left, right)
            };
            assert_eq!(
                compare(high_bit, zero.clone()).operand_view().constant(),
                Some(matches!(
                    format,
                    MachineIntegerType::Int8 | MachineIntegerType::Int16
                ))
            );
            let word = OldMachineTerm::constant(0);
            let stored = compare(word.clone(), zero.clone());
            assert!(stored.available_written().is_none());
            let (ty, relation, [left, right]) = stored.producer_view().comparison().unwrap();
            assert_eq!((ty, relation), (format, CompareRelation::LessThan));
            assert_eq!(left.literal(), Some(word));
            assert_eq!(right.literal(), Some(zero));
        }
    }

    #[test]
    fn comparisons_of_full_width_128_bit_values_keep_signed_order_and_word_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let literal = |bits| {
                OldMachineTerm::machine_constant(MachineIntegerConstant::from_term_bits(
                    format.format(),
                    bits,
                ))
            };
            let compare =
                |op, left, right| StoredConditionTerm::machine_compare(format, op, left, right);
            let high_bit = 1_u128 << 127;
            let less = compare(
                CompareRelation::LessThan,
                literal(high_bit),
                literal(high_bit - 1),
            );
            assert_eq!(
                less.operand_view().constant(),
                Some(format == MachineIntegerType::Int128)
            );
            let x = OldMachineTerm::Variable(Variable(971_109));
            let reflexive = compare(CompareRelation::Equal, x.clone(), x.clone());
            assert_eq!(reflexive.operand_view().constant(), Some(true));
            let equal = compare(CompareRelation::Equal, x, literal(high_bit));
            let (ty, relation, [left, right]) = equal.producer_view().comparison().unwrap();
            assert_eq!(
                (ty, relation),
                (MachineIntegerType::Int128, CompareRelation::Equal)
            );
            assert_eq!(left.variable(), Some(&Variable(971_109)));
            assert_eq!(right.literal(), Some(literal(high_bit)));
        }
    }

    #[test]
    fn signed_word_orders_read_unsigned_literals_as_bits_and_retain_reflexive_premises() {
        let _session = crate::kernel::VerificationSession::enter();
        type Order = fn(OldMachineTerm, OldMachineTerm) -> StoredConditionTerm;
        let orders: [(CompareRelation, Order); 4] = [
            (
                CompareRelation::LessThan,
                StoredConditionTerm::signed_less_than,
            ),
            (
                CompareRelation::LessEqual,
                StoredConditionTerm::signed_less_equal,
            ),
            (
                CompareRelation::GreaterThan,
                StoredConditionTerm::signed_greater_than,
            ),
            (
                CompareRelation::GreaterEqual,
                StoredConditionTerm::signed_greater_equal,
            ),
        ];
        let x = OldMachineTerm::Variable(Variable(971_110));
        for (relation, compare) in orders {
            let minimum = OldMachineTerm::uint32_constant(i32::MIN as u32);
            let closed = compare(minimum.clone(), OldMachineTerm::constant(1));
            assert_eq!(
                closed.operand_view().constant(),
                Some(relation.holds(i32::MIN, 1))
            );
            let sum = OldMachineTerm::Binary {
                format: MachineIntegerType::Int32,
                op: MachineBinaryOp::Add,
                left: Box::new(OldMachineTerm::constant(2)),
                right: Box::new(OldMachineTerm::constant(3)),
            };
            assert_eq!(
                compare(sum, OldMachineTerm::constant(4))
                    .operand_view()
                    .constant(),
                Some(relation.holds(5, 4))
            );
            let mixed = compare(x.clone(), minimum);
            assert!(mixed.available_written().is_none());
            let (ty, actual, [left, right]) = mixed.producer_view().comparison().unwrap();
            assert_eq!((ty, actual), (MachineIntegerType::Int32, relation));
            assert_eq!(left.variable(), Some(&Variable(971_110)));
            assert_eq!(
                right.literal(),
                Some(OldMachineTerm::constant(i32::MIN as u32))
            );
            assert!(
                compare(x.clone(), x.clone())
                    .producer_view()
                    .comparison()
                    .is_some()
            );
        }
    }

    #[test]
    fn surface_word32_comparisons_keep_signed_relations_and_written_operands() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = crate::kernel::VerificationSession::enter();
        let word = OldMachineTerm::Variable(Variable(971_113));
        let sum = OldMachineTerm::add(word, OldMachineTerm::constant(1));
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let read = OldMachineTerm::read_named(
            point,
            Address::symbolic(Variable(971_114)),
            LoadKind::Int32,
        );
        let minimum = OldMachineTerm::uint32_constant(i32::MIN as u32);
        for relation in [
            CompareRelation::Equal,
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
            CompareRelation::GreaterThan,
            CompareRelation::GreaterEqual,
        ] {
            let literal = StoredConditionTerm::signed_word32_comparison(
                relation,
                minimum.clone(),
                OldMachineTerm::constant(1),
            );
            assert_eq!(
                literal.operand_view().constant(),
                Some(relation.holds(i32::MIN, 1))
            );
            for left in [&sum, &read] {
                let condition = StoredConditionTerm::signed_word32_comparison(
                    relation,
                    left.clone(),
                    minimum.clone(),
                );
                let (format, actual, _) = condition.producer_view().comparison().unwrap();
                assert_eq!((format, actual), (MachineIntegerType::Int32, relation));
                let (_, [written, literal]) =
                    condition.written_machine_predicate_operands().unwrap();
                assert_eq!(written, left);
                assert!(matches!(
                    literal,
                    OldMachineTerm::Constant {
                        format: MachineIntegerType::UInt32,
                        bits: 0x8000_0000,
                    }
                ));
                assert!(
                    condition
                        .root()
                        .unwrap()
                        .cached_condition_output()
                        .is_none()
                );
            }
        }
        let negated = StoredConditionTerm::signed_word32_comparison(
            CompareRelation::Equal,
            read.clone(),
            sum.clone(),
        )
        .negated();
        let [guard, no, yes] = negated.producer_view().conditional().unwrap();
        assert_eq!((no.constant(), yes.constant()), (Some(false), Some(true)));
        let (format, relation, [left, right]) = guard.comparison().unwrap();
        assert_eq!(
            (format, relation),
            (MachineIntegerType::Int32, CompareRelation::Equal)
        );
        assert_eq!(left.written_predicate_operand().as_ref(), &read);
        assert!(matches!(
            right,
            MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::MachineBinary { .. })
        ));
        assert_eq!(right.written_predicate_operand().as_ref(), &sum);
    }

    #[test]
    fn unsigned_word_orders_keep_mask_boundaries_and_equality_keeps_its_format() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::Variable(Variable(971_111));
        let masked = OldMachineTerm::bitwise_and(x.clone(), OldMachineTerm::uint32_constant(255));
        let bound = |bits| OldMachineTerm::uint32_constant(bits);
        let below = StoredConditionTerm::unsigned_less_than(masked.clone(), bound(256));
        assert_eq!(below.operand_view().constant(), Some(true));
        let above = StoredConditionTerm::unsigned_greater_than(masked.clone(), bound(255));
        assert_eq!(above.operand_view().constant(), Some(false));
        let boundary = StoredConditionTerm::unsigned_less_than(masked, bound(255));
        assert!(boundary.available_written().is_none());
        let (format, relation, _) = boundary.producer_view().comparison().unwrap();
        assert_eq!(
            (format, relation),
            (MachineIntegerType::UInt32, CompareRelation::LessThan)
        );
        let signed = StoredConditionTerm::int32_equal(x.clone(), bound(u32::MAX));
        let unsigned = StoredConditionTerm::uint32_equal(x, bound(u32::MAX));
        for (condition, expected) in [
            (&signed, MachineIntegerType::Int32),
            (&unsigned, MachineIntegerType::UInt32),
        ] {
            assert!(condition.available_written().is_none());
            let (format, relation, [_, right]) = condition.producer_view().comparison().unwrap();
            assert_eq!((format, relation), (expected, CompareRelation::Equal));
            assert_eq!(right.literal(), Some(OldMachineTerm::constant(u32::MAX)));
        }
        assert_eq!(signed, unsigned);
    }

    #[test]
    fn retained_comparison_constructors_match_native_reductions() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            let variable = OldMachineTerm::Variable(Variable(971_100));
            let constant = |value| {
                OldMachineTerm::machine_constant(
                    MachineIntegerConstant::from_signed(format.format(), value).unwrap(),
                )
            };
            let values = [
                variable.clone(),
                constant(0),
                constant(1),
                OldMachineTerm::machine_constant(MachineIntegerConstant::from_term_bits(
                    format.format(),
                    format.format().mask(),
                )),
                // A differently tagged word may still be readable at this format.
                OldMachineTerm::int64_constant(-1),
                OldMachineTerm::int64_constant(i64::MIN),
                OldMachineTerm::uint32_constant(u32::MAX),
                OldMachineTerm::uint64_constant(u64::MAX),
                OldMachineTerm::Binary {
                    format,
                    op: MachineBinaryOp::BitwiseAnd,
                    left: Box::new(variable),
                    right: Box::new(constant(1)),
                },
            ];
            for relation in [
                CompareRelation::Equal,
                CompareRelation::LessThan,
                CompareRelation::LessEqual,
                CompareRelation::GreaterThan,
                CompareRelation::GreaterEqual,
            ] {
                for left in &values {
                    for right in &values {
                        let expected = StoredConditionTerm::machine_compare(
                            format,
                            relation,
                            left.clone(),
                            right.clone(),
                        );
                        if format.format().bits() == 64
                            && expected.producer_view().comparison().is_some()
                        {
                            assert!(expected.root().is_some(), "{format:?} {relation:?}");
                        }
                        let mut import = KernelTermImport::default();
                        let arguments =
                            [import.machine(format, left), import.machine(format, right)];
                        let actual = KernelTerm::boolean_comparison(format, relation, arguments);
                        if matches!(left, OldMachineTerm::Constant { .. })
                            && matches!(right, OldMachineTerm::Constant { .. })
                        {
                            assert_eq!(
                                actual,
                                expected.kernel_operand(),
                                "{format:?} {relation:?} {left:?} {right:?}"
                            );
                        }
                        let restored = KernelTermExport::stored_condition(&actual).unwrap();
                        assert_eq!(
                            format!("{restored:?}"),
                            format!("{expected:?}"),
                            "{format:?} {relation:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn alignment_mask_borrows_its_address_in_either_order() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(971_104)).into_shared();
        let format = MachineIntegerType::UInt64;
        let numeric = KernelTerm::shared_pointer_address_observation(
            format,
            address.clone(),
            AddressObjectClass::NONE,
        );
        let mask = KernelMachineLiteral::UInt64(7).guard_operand(format);
        for args in [[numeric.clone(), mask.clone()], [mask, numeric.clone()]] {
            let masked =
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::BitwiseAnd, args);
            let (pointer, alignment) = MachineOperandView::Shared(&masked)
                .pointer_alignment(MachineOperandView::integer_address)
                .unwrap();
            assert!(pointer.same_handle(&address));
            assert_eq!(alignment, 8);
            assert!(numeric.0.machine_leaf.0.get().is_none());
        }
    }

    #[test]
    fn stored_logical_word64_equality_matches_written_lowering() {
        use crate::kernel::machine_integer::comparison::logical_condition_for_operand_views;
        let _session = crate::kernel::VerificationSession::enter();
        let address = OldMachineTerm::IntegerAddress(
            Box::new(Address::symbolic(Variable(971_105))),
            AddressObjectClass::NONE,
        );
        let binary = |op, left, right| OldMachineTerm::Binary {
            format: MachineIntegerType::UInt64,
            op,
            left: Box::new(left),
            right: Box::new(right),
        };
        let values = [
            OldMachineTerm::Variable(Variable(971_106)),
            OldMachineTerm::int64_constant(-1),
            OldMachineTerm::uint64_constant(0),
            binary(
                MachineBinaryOp::Add,
                OldMachineTerm::uint64_constant(1),
                OldMachineTerm::uint64_constant(2),
            ),
            binary(
                MachineBinaryOp::BitwiseAnd,
                OldMachineTerm::uint64_constant(7),
                address.clone(),
            ),
            address,
        ];
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            for left in &values {
                for right in &values {
                    let expected = logical_condition_for_operand_views(
                        format,
                        CompareRelation::Equal,
                        [
                            MachineOperandView::Old(left),
                            MachineOperandView::Old(right),
                        ],
                    );
                    let stored = StoredConditionTerm::logical_word64_equality(
                        format,
                        left.clone(),
                        right.clone(),
                        false,
                    );
                    let root = stored.root().unwrap();
                    assert!(!root.has_cached_native_argument());
                    let actual = KernelTermExport::stored_condition(root).unwrap();
                    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
                }
            }
        }
    }

    #[test]
    fn unsigned_word64_mask_proves_only_a_strictly_larger_bound() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::Variable(Variable(971_115));
        let mask = OldMachineTerm::uint64_constant(7);
        for (left, right) in [(variable.clone(), mask.clone()), (mask.clone(), variable)] {
            let masked = OldMachineTerm::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::BitwiseAnd,
                left: Box::new(left),
                right: Box::new(right),
            };
            let strict = StoredConditionTerm::uint64_less_than(masked.clone(), mask.clone());
            let (format, relation, _) = strict.producer_view().comparison().unwrap();
            assert_eq!(
                (format, relation),
                (MachineIntegerType::UInt64, CompareRelation::LessThan)
            );
            assert_eq!(
                StoredConditionTerm::uint64_less_than(masked, OldMachineTerm::uint64_constant(8))
                    .producer_view()
                    .constant(),
                Some(true)
            );
        }
    }

    #[test]
    fn retained_comparison_constructors_preserve_address_and_mask_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = OldMachineTerm::IntegerAddress(
            Box::new(Address::symbolic(Variable(971_103))),
            crate::kernel::AddressObjectClass::NONE,
        );
        let values = [
            address.clone(),
            OldMachineTerm::uint64_constant(0),
            OldMachineTerm::uint64_constant(u64::MAX),
            OldMachineTerm::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::BitwiseAnd,
                left: Box::new(address),
                right: Box::new(OldMachineTerm::uint64_constant(7)),
            },
        ];
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            for relation in [
                CompareRelation::Equal,
                CompareRelation::LessThan,
                CompareRelation::LessEqual,
                CompareRelation::GreaterThan,
                CompareRelation::GreaterEqual,
            ] {
                for left in &values {
                    for right in &values {
                        let expected = StoredConditionTerm::machine_compare(
                            format,
                            relation,
                            left.clone(),
                            right.clone(),
                        );
                        let mut import = KernelTermImport::default();
                        let arguments =
                            [import.machine(format, left), import.machine(format, right)];
                        let result = KernelTerm::boolean_comparison(format, relation, arguments);
                        if expected.as_pointer_alignment().is_some() {
                            assert_eq!(result, expected.kernel_operand());
                        }
                        let actual = KernelTermExport::stored_condition(&result).unwrap();
                        assert_eq!(
                            format!("{actual:?}"),
                            format!("{expected:?}"),
                            "{format:?} {relation:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn retained_boolean_bit_substitution_matches_native_reductions() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(971_101);
        for format in crate::kernel::machine_integer::FORMATS {
            let zero = OldMachineTerm::machine_constant(
                MachineIntegerConstant::from_signed(format.format(), 0).unwrap(),
            );
            let one = OldMachineTerm::machine_constant(
                MachineIntegerConstant::from_signed(format.format(), 1).unwrap(),
            );
            let term = if format.format().bits() == 128 {
                OldMachineTerm::Variable(variable)
            } else {
                OldMachineTerm::Binary {
                    format,
                    op: MachineBinaryOp::Add,
                    left: Box::new(OldMachineTerm::Variable(variable)),
                    right: Box::new(zero.clone()),
                }
            };
            for relation in [
                CompareRelation::Equal,
                CompareRelation::LessThan,
                CompareRelation::GreaterEqual,
            ] {
                let source = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    relation,
                    [&term, &one],
                );
                let root = KernelTermImport::default().stored_condition(&source);
                let mapped =
                    crate::kernel::reasoning::substitute_bitvector_variable(&term, variable, &one);
                let expected = if relation == CompareRelation::Equal
                    && format == MachineIntegerType::Int64
                {
                    StoredConditionTerm::from_written_machine_comparison(
                        format,
                        relation,
                        [&mapped, &one],
                    )
                } else if relation != CompareRelation::Equal && format.format().bits() <= 64 {
                    crate::kernel::machine_integer::comparison::logical_condition_for_operand_views(
                        format,
                        relation,
                        [&mapped, &one].map(crate::kernel::MachineOperandView::Old),
                    )
                } else {
                    StoredConditionTerm::machine_compare(format, relation, mapped, one.clone())
                };
                let actual =
                    crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                        &root, variable, &one,
                    )
                    .unwrap();
                let actual = KernelTermExport::stored_condition(&actual).unwrap();
                assert_eq!(
                    format!("{actual:?}"),
                    format!("{expected:?}"),
                    "{format:?} {relation:?}"
                );
            }
        }
    }
}
