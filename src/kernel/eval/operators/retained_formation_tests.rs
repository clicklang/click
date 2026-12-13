// TODO(M5-delete): A. These tests compare exact_pointer_offset_i64_with_guards
// results through structural_value() against old-form constructors; they go
// with the old form once the offset reconstruction returns roots.
use super::*;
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

fn retained(ty: MachineIntegerType, term: &OldMachineTerm) -> SharedMachineIntegerTerm {
    MachineOperandView::Shared(&KernelTerm::retained_machine_operand(
        ty,
        MachineOperandView::Old(term),
    ))
    .retain(ty)
}

#[test]
fn exact_coordinate_reconstruction_preserves_native_signed_shapes() {
    let _session = crate::kernel::VerificationSession::enter();
    use MachineIntegerType as T;
    let variable = OldMachineTerm::var(Variable(993100));
    for ty in [T::Int32, T::Int64, T::UInt64] {
        let constant = |n| match ty {
            T::Int32 => OldMachineTerm::constant(n as u32),
            T::Int64 => OldMachineTerm::int64_constant(n),
            T::UInt64 => OldMachineTerm::uint64_constant(n as u64),
            _ => unreachable!(),
        };
        let raw = |a, b| OldMachineTerm::written_binary(ty, MachineBinaryOp::Add, a, b);
        for value in [
            variable.clone(),
            constant(0),
            constant(1),
            constant(-1),
            raw(constant(2), constant(3)),
            raw(variable.clone(), constant(0)),
            raw(
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::constant(true),
                    then_term: Box::new(constant(2)),
                    else_term: Box::new(constant(3)),
                },
                constant(5),
            ),
            raw(
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(993102)),
                    then_term: Box::new(constant(2)),
                    else_term: Box::new(constant(3)),
                },
                constant(5),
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
                let expected = if ty != T::Int32 && stride == 0 {
                    OldMachineTerm::int64_constant(0)
                } else {
                    OldMachineTerm::int64_multiply(
                        if ty == T::Int32 {
                            OldMachineTerm::int64_from_32(value.clone())
                        } else {
                            value.clone()
                        },
                        OldMachineTerm::int64_constant(stride),
                    )
                };
                assert_eq!(
                    actual.unwrap().structural_value(),
                    &expected,
                    "{ty:?} {value:?} * {stride}"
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
            retained(T::UInt64, &OldMachineTerm::uint64_constant(value)),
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
        let variable = OldMachineTerm::var(Variable(993200));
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
        for n in [-1, 0, 16, 17, 1 << 32] {
            let literal = if ty == T::UInt64 {
                OldMachineTerm::uint64_constant(n as u64)
            } else {
                OldMachineTerm::int64_constant(n)
            };
            let context = root.clone().assume_condition_field(
                StoredConditionTerm::machine_compare(
                    ty,
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(&variable),
                        crate::kernel::MachineOperandView::Old(&literal),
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
        let read = OldMachineTerm::read_named(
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
    let size = AllocationSize::uint64(crate::kernel::StoredMachineTerm::from_written_word(
        crate::kernel::MachineIntegerType::UInt64,
        OldMachineTerm::uint64_constant(64),
    ));
    let index = OldMachineTerm::var(Variable(993400));
    let offset = AddressOffset::int32_scaled(retained(ty, &index), 4);
    let exports = KernelTermExport::machine_export_count();
    let guards = wide_block_bounds_of_32_bit_offset(&offset.clone(), &size).unwrap();
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    for n in [-1, 0, 16, 17] {
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(index.clone(), OldMachineTerm::constant(n as u32)),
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
fn extension_constant_readings_keep_native_literal_requirements() {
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
        let constant = |n| match source {
            T::Int64 => OldMachineTerm::int64_constant(n),
            T::UInt32 => OldMachineTerm::uint32_constant(n as u32),
            _ => OldMachineTerm::constant(n as u32),
        };
        for operand in [
            constant(3),
            OldMachineTerm::written_binary(source, MachineBinaryOp::Add, constant(1), constant(2)),
        ] {
            let native = encoding.unary(source, destination).build_raw(operand);
            let shared = retained(destination, &native);
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                shared.operand_view().int64_constant(),
                native.int64_as_const()
            );
            assert_eq!(
                shared.operand_view().uint64_constant(),
                native.uint64_as_const()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn widened_index_order_keeps_its_common_format_with_separate_bounds() {
    let _session = crate::kernel::VerificationSession::enter();

    use MachineIntegerType as T;
    let i = OldMachineTerm::var(Variable(993120));
    let n = OldMachineTerm::var(Variable(993121));
    let wide_i = retained(T::Int32, &i).checking_cast_operand(T::Int64);
    let query = formation_comparison(
        T::Int64,
        CompareRelation::LessEqual,
        wide_i.operand_view(),
        MachineOperandView::Old(&n),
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
    let native = crate::kernel::StoredConditionTerm::int64_signed_less_equal(
        OldMachineTerm::int64_from_32(i.clone()),
        n.clone(),
    );
    let bounds = [
        StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(0), i.clone()),
        StoredConditionTerm::signed_less_than(i, OldMachineTerm::constant(10)),
        StoredConditionTerm::machine_compare(
            T::UInt64,
            CompareRelation::LessEqual,
            [
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(10)),
                crate::kernel::MachineOperandView::Old(&n),
            ],
        ),
        StoredConditionTerm::machine_compare(
            T::UInt64,
            CompareRelation::LessEqual,
            [
                crate::kernel::MachineOperandView::Old(&n),
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(100)),
            ],
        ),
    ];
    let mut context = PureFactContext::new();
    for bound in bounds {
        context = context.assume_condition_field(bound, true);
    }
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        context.decide_boolean_operand(native.producer_view()),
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
