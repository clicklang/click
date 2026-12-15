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
    use crate::kernel::test_terms::{self as terms, root_condition as guards};
    #[test]
    fn narrow_comparisons_fold_only_literals_of_the_written_format() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
        ] {
            let zero = terms::machine_literal(format, 0);
            let high_bit = terms::machine_literal(format, 1 << (format.format().bits() - 1));
            let compare = |left, right| {
                StoredConditionTerm::machine_compare(
                    format,
                    CompareRelation::LessThan,
                    [
                        crate::kernel::MachineOperandView::Shared(&left),
                        crate::kernel::MachineOperandView::Shared(&right),
                    ],
                )
            };
            assert_eq!(
                compare(high_bit, zero.clone()).operand_view().constant(),
                Some(matches!(
                    format,
                    MachineIntegerType::Int8 | MachineIntegerType::Int16
                ))
            );
            let word = terms::int32_literal(0);
            let stored = compare(word.clone(), zero.clone());

            let (ty, relation, [left, right]) = stored.producer_view().comparison().unwrap();
            assert_eq!((ty, relation), (format, CompareRelation::LessThan));
            assert_eq!(
                left.written_literal_bits(),
                Some((MachineIntegerType::Int32, 0))
            );
            assert_eq!(right.written_literal_bits(), Some((format, 0)));
        }
    }

    #[test]
    fn comparisons_of_full_width_128_bit_values_keep_signed_order_and_word_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let literal = |bits| KernelTerm::machine_word(format, bits);
            let compare = |op, left, right| {
                StoredConditionTerm::machine_compare(
                    format,
                    op,
                    [
                        crate::kernel::MachineOperandView::Shared(&left),
                        crate::kernel::MachineOperandView::Shared(&right),
                    ],
                )
            };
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
            let x = terms::machine_variable(format, Variable(971_109));
            let reflexive = compare(CompareRelation::Equal, x.clone(), x.clone());
            assert_eq!(reflexive.operand_view().constant(), Some(true));
            let equal = compare(CompareRelation::Equal, x, literal(high_bit));
            let (ty, relation, [left, right]) = equal.producer_view().comparison().unwrap();
            assert_eq!(
                (ty, relation),
                (MachineIntegerType::Int128, CompareRelation::Equal)
            );
            assert_eq!(left.variable(), Some(&Variable(971_109)));
            assert_eq!(right.written_literal_bits(), Some((format, high_bit)));
        }
    }

    #[test]
    fn signed_word_orders_read_unsigned_literals_as_bits_and_retain_reflexive_premises() {
        let _session = crate::kernel::VerificationSession::enter();
        type Order = fn(KernelTerm, KernelTerm) -> StoredConditionTerm;
        let orders: [(CompareRelation, Order); 4] = [
            (CompareRelation::LessThan, guards::signed_less_than),
            (CompareRelation::LessEqual, guards::signed_less_equal),
            (CompareRelation::GreaterThan, guards::signed_greater_than),
            (CompareRelation::GreaterEqual, guards::signed_greater_equal),
        ];
        let x = terms::int32_variable(971_110);
        for (relation, compare) in orders {
            let minimum = terms::uint32_literal(i32::MIN as u32);
            let closed = compare(minimum.clone(), terms::int32_literal(1));
            assert_eq!(
                closed.operand_view().constant(),
                Some(relation.holds(i32::MIN, 1))
            );
            let sum = terms::machine_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                terms::int32_literal(2),
                terms::int32_literal(3),
            );
            assert_eq!(
                compare(sum, terms::int32_literal(4))
                    .operand_view()
                    .constant(),
                Some(relation.holds(5, 4))
            );
            let mixed = compare(x.clone(), minimum);

            let (ty, actual, [left, right]) = mixed.producer_view().comparison().unwrap();
            assert_eq!((ty, actual), (MachineIntegerType::Int32, relation));
            assert_eq!(left.variable(), Some(&Variable(971_110)));
            assert_eq!(
                right.written_literal_bits(),
                Some((MachineIntegerType::Int32, i32::MIN as u32 as u128))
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
    fn written_promoted_read_predicates_keep_the_selected_read_atom() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};

        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(971_115));
        let destination = MachineIntegerType::Int32;
        let baseline = KernelTermExport::machine_export_count();
        for (source, kind) in [
            (MachineIntegerType::Int16, LoadKind::Int16),
            (MachineIntegerType::UInt16, LoadKind::UInt16),
        ] {
            let read = KernelTerm::scalar_read_descriptor(source, &point, &cell, kind)
                .expect("retained narrow read");
            let cast = read.checking_machine_cast(source, destination);
            let predicate = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                destination,
                CompareRelation::Equal,
                [cast, KernelTerm::int32_literal(0)],
            ))
            .expect("promoted equality");
            let (format, relation, [word, zero]) = predicate
                .producer_view()
                .comparison()
                .expect("written promoted operands");
            assert_eq!((format, relation), (destination, CompareRelation::Equal));
            let (written_source, operand) = word
                .narrow_widening32_operand()
                .expect("generic narrow widening");
            assert_eq!(written_source, source);
            assert_eq!(zero.written_word32_bits(), Some(0));
            let (selected, selected_cell, selected_kind) =
                operand.written_read_point().expect("selected cell read");
            assert!(selected.written_read_key() == point.written_read_key());
            assert_eq!(selected_cell, cell);
            assert_eq!(selected_kind, kind);
            assert!(!read.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::machine_export_count(), baseline);
    }

    #[test]
    fn surface_word32_comparisons_keep_signed_relations_and_written_operands() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = crate::kernel::VerificationSession::enter();
        let word = terms::int32_variable(971_113);
        let sum = terms::int32_add(word, terms::int32_literal(1));
        let compare = |relation, left: &KernelTerm, right: &KernelTerm| {
            StoredConditionTerm::signed_word32_comparison_views(relation, left.into(), right.into())
        };
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let read = terms::machine_read(
            MachineIntegerType::Int32,
            point,
            Address::symbolic(Variable(971_114)),
            LoadKind::Int32,
        );
        let minimum = terms::uint32_literal(i32::MIN as u32);
        for relation in [
            CompareRelation::Equal,
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
            CompareRelation::GreaterThan,
            CompareRelation::GreaterEqual,
        ] {
            let literal = compare(relation, &minimum, &terms::int32_literal(1));
            assert_eq!(
                literal.operand_view().constant(),
                Some(relation.holds(i32::MIN, 1))
            );
            for left in [&sum, &read] {
                let condition = compare(relation, left, &minimum);
                let (format, actual, [written, literal]) =
                    condition.producer_view().comparison().unwrap();
                assert_eq!((format, actual), (MachineIntegerType::Int32, relation));
                assert!(written.same_predicate_operand(left.into()));
                assert_eq!(
                    literal.written_literal_bits(),
                    Some((MachineIntegerType::UInt32, 0x8000_0000))
                );
            }
        }
        let negated = compare(CompareRelation::Equal, &read, &sum).negated();
        let [guard, no, yes] = negated.producer_view().conditional().unwrap();
        assert_eq!((no.constant(), yes.constant()), (Some(false), Some(true)));
        let (format, relation, [left, right]) = guard.comparison().unwrap();
        assert_eq!(
            (format, relation),
            (MachineIntegerType::Int32, CompareRelation::Equal)
        );
        assert!(left.same_predicate_operand((&read).into()));
        assert!(matches!(
            right,
            MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::MachineBinary { .. })
        ));
        assert!(right.same_predicate_operand((&sum).into()));
    }

    #[test]
    fn unsigned_word_orders_keep_mask_boundaries_and_equality_keeps_its_format() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{int32_binary, int32_variable, uint32_literal};
        let x = int32_variable(971_111);
        let masked = int32_binary(
            crate::kernel::MachineBinaryOp::BitwiseAnd,
            x.clone(),
            uint32_literal(255),
        );
        let compare = |format, relation, left: &KernelTerm, bound| {
            StoredConditionTerm::word32_compare_views(
                format,
                relation,
                [left, &uint32_literal(bound)].map(MachineOperandView::Shared),
            )
        };
        let order = |relation, bound| compare(MachineIntegerType::UInt32, relation, &masked, bound);
        let below = order(CompareRelation::LessThan, 256);
        assert_eq!(below.operand_view().constant(), Some(true));
        let above = order(CompareRelation::GreaterThan, 255);
        assert_eq!(above.operand_view().constant(), Some(false));
        let boundary = order(CompareRelation::LessThan, 255);
        let (format, relation, _) = boundary.producer_view().comparison().unwrap();
        assert_eq!(
            (format, relation),
            (MachineIntegerType::UInt32, CompareRelation::LessThan)
        );
        let signed = compare(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &x,
            u32::MAX,
        );
        let unsigned = compare(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            &x,
            u32::MAX,
        );
        for (condition, expected) in [
            (&signed, MachineIntegerType::Int32),
            (&unsigned, MachineIntegerType::UInt32),
        ] {
            let (format, relation, [_, right]) = condition.producer_view().comparison().unwrap();
            assert_eq!((format, relation), (expected, CompareRelation::Equal));
            assert_eq!(
                right.written_literal_bits(),
                Some((MachineIntegerType::Int32, u128::from(u32::MAX)))
            );
        }
        assert_eq!(signed, unsigned);
    }

    #[test]
    fn retained_comparisons_use_the_declared_sign_and_keep_unreadable_literals() {
        use CompareRelation::*;
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            let mask = format.format().mask();
            let high = 1u128 << (format.format().bits() - 1);
            let word = |bits| KernelTerm::machine_word(format, bits);
            let signed = format.format().is_signed();
            for (a, b, less, equal) in [
                (0, 1, true, false),
                (1, 1, false, true),
                (mask, 0, signed, false),
                (high, high - 1, signed, false),
                (0, mask, !signed, false),
            ] {
                for (relation, truth) in [
                    (Equal, equal),
                    (LessThan, less),
                    (LessEqual, less || equal),
                    (GreaterThan, !less && !equal),
                    (GreaterEqual, !less),
                ] {
                    assert_eq!(
                        KernelTerm::boolean_comparison(format, relation, [word(a), word(b)]),
                        KernelTerm::boolean_literal(truth),
                        "{format:?} {relation:?} {a} {b}"
                    );
                }
            }
            let x = terms::machine_variable(format, Variable(971_100));
            for relation in [Equal, LessThan, LessEqual, GreaterThan, GreaterEqual] {
                let value = KernelTerm::boolean_comparison(format, relation, [x.clone(), word(1)]);
                let (stored, actual, [left, right]) =
                    BooleanOperandView::Shared(&value).comparison().unwrap();
                let expected = match (relation, format) {
                    (Equal, T::UInt64) => T::Int64,
                    (Equal, T::UInt128) => T::Int128,
                    _ => format,
                };
                assert_eq!((stored, actual), (expected, relation));
                assert_eq!(left.variable(), Some(&Variable(971_100)));
                assert_eq!(right.written_literal_bits().unwrap().1, 1);
            }
        }
        for (format, a, b, expected) in [
            (
                T::Int64,
                terms::int64_literal(-1),
                terms::uint64_literal(u64::MAX),
                Some(true),
            ),
            (
                T::UInt64,
                terms::int64_literal(i64::MIN),
                terms::uint64_literal(0),
                Some(false),
            ),
            (
                T::UInt32,
                terms::uint32_literal(u32::MAX),
                terms::int32_literal(u32::MAX),
                Some(true),
            ),
            (
                T::Int128,
                terms::int64_literal(-1),
                terms::uint64_literal(u64::MAX),
                None,
            ),
        ] {
            let root = KernelTerm::boolean_comparison(format, Equal, [a, b]);
            assert_eq!(BooleanOperandView::Shared(&root).constant(), expected);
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
    fn logical_word64_equality_folds_closed_arithmetic_in_place() {
        use crate::kernel::machine_integer::comparison::logical_condition_for_operand_views;
        let _session = crate::kernel::VerificationSession::enter();
        let sum = terms::machine_binary(
            MachineIntegerType::UInt64,
            MachineBinaryOp::Add,
            terms::uint64_literal(1),
            terms::uint64_literal(2),
        );
        let variable = terms::uint64_var(Variable(971_106));
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            for pair in [[&sum, &variable], [&variable, &sum]] {
                let stored = logical_condition_for_operand_views(
                    format,
                    CompareRelation::Equal,
                    pair.map(MachineOperandView::Shared),
                );
                let (_, relation, arguments) = stored.producer_view().comparison().unwrap();
                assert_eq!(relation, CompareRelation::Equal);
                for (arg, expected) in arguments.into_iter().zip(pair) {
                    if expected == &variable {
                        assert_eq!(arg.variable(), Some(&Variable(971_106)));
                    } else {
                        assert_eq!(arg.written_literal_bits().unwrap().1, 3);
                    }
                }
                assert!(!stored.root().unwrap().has_cached_native_argument());
            }
        }
    }

    #[test]
    fn unsigned_word64_mask_proves_only_a_strictly_larger_bound() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = terms::uint64_var(Variable(971_115));
        let mask = terms::uint64_literal(7);
        for (left, right) in [(variable.clone(), mask.clone()), (mask.clone(), variable)] {
            let masked = terms::machine_binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseAnd,
                left,
                right,
            );
            let strict = guards::uint64_less_than(masked.clone(), mask.clone());
            let (format, relation, _) = strict.producer_view().comparison().unwrap();
            assert_eq!(
                (format, relation),
                (MachineIntegerType::UInt64, CompareRelation::LessThan)
            );
            assert_eq!(
                guards::uint64_less_than(masked, terms::uint64_literal(8))
                    .producer_view()
                    .constant(),
                Some(true)
            );
        }
    }

    #[test]
    fn retained_comparison_constructors_preserve_address_and_mask_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        use CompareRelation::*;
        use MachineIntegerType as T;
        let pointer = Address::symbolic(Variable(971_103));
        let address = terms::integer_address(&pointer);
        let zero = terms::uint64_literal(0);
        let max = terms::uint64_literal(u64::MAX);
        let masked = terms::machine_binary(
            T::UInt64,
            MachineBinaryOp::BitwiseAnd,
            address.clone(),
            terms::uint64_literal(7),
        );
        for format in [T::Int64, T::UInt64] {
            for [word, expected] in [
                [
                    address.clone(),
                    KernelTerm::address_equal([
                        pointer.clone().into_shared(),
                        Address::null().into_shared(),
                    ]),
                ],
                [
                    masked.clone(),
                    KernelTerm::word64_pointer_alignment(&pointer, 8),
                ],
            ] {
                for pair in [[word.clone(), zero.clone()], [zero.clone(), word.clone()]] {
                    assert_eq!(
                        KernelTerm::boolean_comparison(format, Equal, pair),
                        expected
                    );
                }
                assert_eq!(
                    KernelTerm::boolean_comparison(format, Equal, [word.clone(), word]),
                    KernelTerm::boolean_literal(true)
                );
            }
        }
        for (relation, a, b, truth) in [
            (LessThan, &address, &zero, false),
            (GreaterEqual, &address, &zero, true),
            (LessEqual, &address, &max, true),
            (GreaterThan, &address, &max, false),
            (LessThan, &masked, &max, true),
        ] {
            assert_eq!(
                KernelTerm::boolean_comparison(T::UInt64, relation, [a.clone(), b.clone()]),
                KernelTerm::boolean_literal(truth)
            );
        }
    }

    #[test]
    fn retained_boolean_bit_substitution_observes_the_declared_width() {
        use crate::kernel::test_terms::{machine_binary, machine_literal, machine_variable};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(971_101);
        for format in crate::kernel::machine_integer::FORMATS {
            let one = machine_literal(format, 1);
            let var = machine_variable(format, variable);
            let term = if format.format().bits() == 128 {
                var
            } else {
                machine_binary(
                    format,
                    MachineBinaryOp::Add,
                    var,
                    machine_literal(format, 0),
                )
            };
            for relation in [
                CompareRelation::Equal,
                CompareRelation::LessThan,
                CompareRelation::GreaterEqual,
            ] {
                let root = KernelTerm::boolean_comparison_raw(
                    format,
                    relation,
                    [term.clone(), one.clone()],
                );
                let operands = [MachineOperandView::Shared(&one); 2];
                let expected = if relation == CompareRelation::Equal
                    && format == MachineIntegerType::Int64
                {
                    KernelTerm::boolean_comparison_raw(format, relation, [one.clone(), one.clone()])
                } else if relation != CompareRelation::Equal && format.format().bits() <= 64 {
                    crate::kernel::machine_integer::comparison::logical_condition_for_operand_views(
                        format, relation, operands,
                    )
                    .kernel_operand()
                } else {
                    KernelTerm::boolean_comparison(format, relation, [one.clone(), one.clone()])
                };
                let exports = KernelTermExport::machine_export_count();
                let actual =
                    crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                        &root, variable, &one,
                    )
                    .unwrap();
                assert_eq!(actual, expected, "{format:?} {relation:?}");
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}
