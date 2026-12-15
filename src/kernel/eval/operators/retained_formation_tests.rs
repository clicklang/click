use super::*;
use crate::kernel::test_terms as t;
use crate::kernel::{KernelTermExport, KernelType, MachineBinaryOp};

#[test]
fn symbolic_subobject_bounds_read_retained_layout_widths() {
    use crate::kernel::{AccessExtent, SymbolicLayoutName, TypeParameterName};

    let _session = crate::kernel::VerificationSession::enter();
    let start = Address::symbolic(Variable(993125));
    let parameter = TypeParameterName::intern("RetainedBoundParameter");
    let other = TypeParameterName::intern("DifferentBoundParameter");
    let layout = SymbolicLayoutName::intern(
        "RetainedBoundLayout",
        vec![("byte".into(), ProgramType::UInt8)],
    );
    let field = start.with_offset(AddressOffset::scale_int64(layout.offset_term(0), 1, true));
    for (written, address, extent, accepted) in [
        (
            parameter.size_term(),
            &start,
            AccessExtent::Object(parameter),
            true,
        ),
        (
            other.size_term(),
            &start,
            AccessExtent::Object(parameter),
            false,
        ),
        (layout.size_term(), &field, AccessExtent::Bytes(1), true),
        (layout.offset_term(0), &field, AccessExtent::Bytes(1), false),
    ] {
        let (name, _) = MachineOperandView::Old(&written).word_call().unwrap();
        let width = KernelTerm::machine_word_call(MachineIntegerType::UInt64, name.into(), vec![]);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            symbolic_field_within_bounds(
                address,
                &start,
                MachineOperandView::Shared(&width),
                extent
            ),
            accepted
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

fn retained(ty: MachineIntegerType, term: &KernelTerm) -> SharedMachineIntegerTerm {
    MachineOperandView::Shared(term).retain(ty)
}

#[test]
fn exact_coordinates_preserve_the_signed_product_and_the_index_spelling() {
    let _session = crate::kernel::VerificationSession::enter();
    use MachineBinaryOp::{Add, Multiply};
    use MachineIntegerType as T;
    for ty in [T::Int32, T::Int64, T::UInt64] {
        let variable = t::machine_variable(ty, Variable(993100));
        let constant = |n: i64| KernelTerm::machine_word(ty, n as u128);
        let raw = |a, b| t::machine_binary(ty, Add, a, b);
        let choice = |guard| t::machine_if(&guard, constant(2), constant(3));
        // Signed extension of a compound Int32 keeps its operand. A 64-bit
        // expression can supply the value of a constant product directly.
        for (value, reading) in [
            (variable.clone(), None),
            (constant(0), Some(0i64)),
            (constant(1), Some(1)),
            (constant(-1), Some(-1)),
            (raw(constant(2), constant(3)), (ty != T::Int32).then_some(5)),
            (raw(variable.clone(), constant(0)), None),
            (
                raw(choice(StoredConditionTerm::constant(true)), constant(5)),
                (ty != T::Int32).then_some(7),
            ),
            (
                raw(
                    choice(StoredConditionTerm::variable(Variable(993102))),
                    constant(5),
                ),
                None,
            ),
        ] {
            for stride in [-4, 0, 1, 4] {
                let offset = if ty == T::Int32 {
                    AddressOffset::int32_scaled(retained(ty, &value), stride)
                } else {
                    AddressOffset::int64_scaled(retained(ty, &value), stride, ty == T::UInt64)
                };
                let mut guards = vec![];
                let exports = KernelTermExport::machine_export_count();
                let actual = exact_pointer_offset_i64_with_guards(&offset.clone(), &mut guards);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                if ty == T::UInt64 && stride < 0 {
                    assert!(actual.is_none());
                    continue;
                }
                let signed = if ty == T::Int32 {
                    if let Some((T::Int32, bits)) =
                        MachineOperandView::Shared(&value).written_literal_bits()
                    {
                        t::int64_literal(i64::from(bits as i32))
                    } else {
                        t::machine_cast_spelled(
                            crate::kernel::MachineCastSpelling::Int64From32,
                            T::Int32,
                            T::Int64,
                            value.clone(),
                        )
                    }
                } else {
                    value.with_machine_observation_type(T::Int64)
                };
                let expected = match (reading, stride) {
                    (_, 0) => t::int64_literal(0),
                    (_, 1) => signed,
                    (Some(n), s) => t::int64_literal(n * s),
                    (None, s) => t::machine_binary(T::Int64, Multiply, signed, t::int64_literal(s)),
                };
                let result = actual.unwrap();
                assert!(
                    crate::kernel::machine_operand_syntax_cmp(
                        result.operand_view(),
                        MachineOperandView::Shared(&expected)
                    )
                    .is_eq(),
                    "{ty:?} {value:?} * {stride} produced {result:?}, expected {expected:?}"
                );
                assert!(
                    guards
                        .iter()
                        .all(|guard| guard.condition.producer_view().overflow().is_none())
                );
            }
        }
    }
    assert!(
        exact_pointer_offset_i64_with_guards(
            &(AddressOffset::variable(Variable(993101))).clone(),
            &mut vec![],
        )
        .is_none()
    );
}

#[test]
fn exact_coordinate_guards_keep_full_width_and_overflow_refusals() {
    let _session = crate::kernel::VerificationSession::enter();
    use MachineIntegerType as T;
    let root = PureFactContext::new();
    for (value, stride, accepted) in [
        (i64::MAX as u64, 1, true),
        (1 << 32, 4, true),
        (1 << 63, 1, false),
        (i64::MAX as u64, 2, false),
    ] {
        let offset = AddressOffset::int64_scaled(
            retained(T::UInt64, &t::uint64_literal(value)),
            stride,
            true,
        );
        let mut guards = vec![];
        assert!(exact_pointer_offset_i64_with_guards(&offset.clone(), &mut guards).is_some());
        assert_eq!(
            guards
                .iter()
                .all(|g| root.decide_boolean_operand(g.condition.producer_view()) == Some(g.value)),
            accepted,
            "guards: {:?}",
            guards
                .iter()
                .map(|g| (
                    &g.condition,
                    g.value,
                    root.decide_boolean_operand(g.condition.producer_view())
                ))
                .collect::<Vec<_>>()
        );
    }
    for (left, right, accepted) in [(i64::MAX, 1, false), (i64::MIN, -1, false), (17, 4, true)] {
        let offset = AddressOffset::raw_add(
            AddressOffset::constant(left),
            AddressOffset::constant(right),
        );
        let mut guards = vec![];
        let _ = exact_pointer_offset_i64_with_guards(&offset.clone(), &mut guards).unwrap();
        assert_eq!(
            guards
                .iter()
                .all(|g| root.decide_boolean_operand(g.condition.producer_view()) == Some(g.value)),
            accepted,
            "guards: {:?}",
            guards
                .iter()
                .map(|g| (
                    &g.condition,
                    g.value,
                    root.decide_boolean_operand(g.condition.producer_view())
                ))
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn retained_block_bounds_require_the_full_index_and_preserve_missing_bounds() {
    let _session = crate::kernel::VerificationSession::enter();
    use MachineIntegerType as T;
    for ty in [T::Int64, T::UInt64] {
        let base = Address::new(
            AddressBase::Concrete("retained-formation".into()),
            AddressOffset::constant(0),
        );
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(base.base.clone(), 64));
        let variable = t::machine_variable(ty, Variable(993200));
        let pointer = base.with_offset(AddressOffset::int64_scaled(
            retained(ty, &variable),
            4,
            ty == T::UInt64,
        ));
        let root = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let guards = address_base_bounds(&state, &pointer, 4, &root).unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(guards.iter().any(|g| {
            root.decide_boolean_operand(g.condition.producer_view())
                .is_none()
        }));
        for n in [-1i64, 0, 16, 17, 1 << 32] {
            let literal = KernelTerm::machine_word(ty, n as u128);
            let context = root.clone().assume_condition_field(
                StoredConditionTerm::machine_compare_views(
                    ty,
                    CompareRelation::Equal,
                    [
                        MachineOperandView::Shared(&variable),
                        MachineOperandView::Shared(&literal),
                    ],
                ),
                true,
            );
            assert_eq!(
                guards.iter().all(
                    |g| context.decide_boolean_operand(g.condition.producer_view())
                        == Some(g.value)
                ),
                (0..=16).contains(&n)
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/eval/operators/retained_formation_tests.rs");
}

#[test]
fn coordinate_reconstruction_keeps_the_selected_read_state() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::new(
        AddressBase::Concrete("coordinate-retained_state".into()),
        AddressOffset::constant(0),
    );
    let before = SymbolicMemory::new()
        .with_block(pointer.base.clone(), 8)
        .store(pointer.clone(), ProgramValue::int64_literal(2));
    let after = before
        .clone()
        .store(pointer.clone(), ProgramValue::int64_literal(3));
    let mut results = vec![];
    for memory in [before, after] {
        let memory = crate::kernel::intern_memory(memory);
        let read = t::read_root(
            MachineIntegerType::Int64,
            ProgramPoint::at(&memory),
            Box::new(pointer.clone()),
            LoadKind::Bits64,
        );
        let offset =
            AddressOffset::int64_scaled(retained(MachineIntegerType::Int64, &read), 4, false);
        let exports = KernelTermExport::machine_export_count();
        let result = exact_pointer_offset_i64_with_guards(&offset.clone(), &mut vec![]).unwrap();
        let (_, _, [operand, _]) = result.operand_view().binary().unwrap();
        assert_eq!(&operand.read().unwrap().0, &memory);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        results.push(result);
    }
    assert_ne!(results[0], results[1]);
}

#[test]
fn wide_block_bounds_keep_signed_extension_and_opaque_offset_refusals() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = MachineIntegerType::Int32;
    let size = AllocationSize::uint64(crate::kernel::test_terms::stored(
        crate::kernel::test_terms::uint64_literal(64),
    ));
    let index = t::int32_variable(993400);
    let offset = AddressOffset::int32_scaled(retained(ty, &index), 4);
    let exports = KernelTermExport::machine_export_count();
    let guards = wide_block_bounds_of_32_bit_offset(&offset.clone(), &size).unwrap();
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    for n in [-1, 0, 16, 17] {
        let context = PureFactContext::new().assume_condition_field(
            t::root_condition::int32_equal(index.clone(), t::int32_literal(n as u32)),
            true,
        );
        assert_eq!(
            guards.iter().all(
                |g| context.decide_boolean_operand(g.condition.producer_view()) == Some(g.value)
            ),
            (0..=16).contains(&n)
        );
    }
    assert!(
        wide_block_bounds_of_32_bit_offset(
            &(AddressOffset::variable(Variable(993401))).clone(),
            &size,
        )
        .is_none()
    );
}

#[test]
fn extensions_read_only_their_declared_literal_inputs() {
    use MachineCastSpelling as E;
    use MachineIntegerType as T;
    let _session = crate::kernel::VerificationSession::enter();
    for (encoding, source, destination) in [
        (E::Int64From32, T::Int32, T::Int64),
        (E::Int64FromUInt32, T::UInt32, T::Int64),
        (E::UInt64From32, T::UInt32, T::UInt64),
        (E::UInt64FromInt32, T::Int32, T::UInt64),
        (E::UInt64FromInt64, T::Int64, T::UInt64),
    ] {
        let constant = |n| KernelTerm::machine_word(source, n);
        for (operand, is_literal) in [
            (constant(3), true),
            (
                t::machine_binary(source, MachineBinaryOp::Add, constant(1), constant(2)),
                false,
            ),
        ] {
            let root = t::machine_cast_spelled(encoding, source, destination, operand);
            let shared = retained(destination, &root);
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                shared.operand_view().int64_constant(),
                is_literal.then_some(3),
                "{encoding:?}"
            );
            assert_eq!(
                shared.operand_view().uint64_constant(),
                (is_literal && destination == T::UInt64).then_some(3),
                "{encoding:?}"
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn widened_index_order_keeps_its_common_format_with_separate_bounds() {
    let _session = crate::kernel::VerificationSession::enter();

    use MachineIntegerType as T;
    let i = t::int32_variable(993120);
    let n = t::uint64_var(Variable(993121));
    let wide_i = retained(T::Int32, &i).checking_cast_operand(T::Int64);
    let query = formation_comparison(
        T::Int64,
        CompareRelation::LessEqual,
        wide_i.operand_view(),
        MachineOperandView::Shared(&n),
    );
    assert_eq!(
        crate::kernel::machine_integer::comparison::comparison_field_view(
            query.producer_view(),
            true
        )
        .unwrap()
        .format,
        T::Int64
    );
    let signed = t::root_condition::int64_signed_less_equal(
        t::machine_cast_spelled(
            crate::kernel::MachineCastSpelling::Int64From32,
            T::Int32,
            T::Int64,
            i.clone(),
        ),
        n.with_machine_observation_type(T::Int64),
    );
    let bounds = [
        t::root_condition::signed_less_equal(t::int32_literal(0), i.clone()),
        t::root_condition::signed_less_than(i, t::int32_literal(10)),
        t::root_condition::uint64_less_equal(t::uint64_literal(10), n.clone()),
        t::root_condition::uint64_less_equal(n, t::uint64_literal(100)),
    ];
    let mut context = PureFactContext::new();
    for bound in bounds {
        context = context.assume_condition_field(bound, true);
    }
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        context.decide_boolean_operand(signed.producer_view()),
        Some(true)
    );
    assert_eq!(
        context.decide_boolean_operand(query.producer_view()),
        Some(true)
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(
        PureFactContext::new().decide_boolean_operand(query.producer_view()),
        None
    );
}
