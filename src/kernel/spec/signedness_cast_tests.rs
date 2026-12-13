use super::*;
use crate::kernel::VerificationSession;

const PAIRS: [(MachineIntegerType, MachineIntegerType); 4] = [
    (MachineIntegerType::Int8, MachineIntegerType::UInt8),
    (MachineIntegerType::Int16, MachineIntegerType::UInt16),
    (MachineIntegerType::Int32, MachineIntegerType::UInt32),
    (MachineIntegerType::Int64, MachineIntegerType::UInt64),
];

pub(super) fn check_native_parity(root: KernelTerm, destination: MachineIntegerType) {
    // Compare explicit tree exports, independently of native handoffs that
    // retain shared numeric call arguments.
    let export = |root: &KernelTerm| {
        let PureFunctionArgument::Value(value) =
            KernelTermExport::default().argument(root).unwrap()
        else {
            panic!("machine result")
        };
        value
    };
    let native = export(&root);
    let expected =
        crate::kernel::machine_integer::conversion::convert_value(native.clone(), destination)
            .unwrap_or_else(|| panic!("could not convert {native:?} to {destination:?}"));
    for count in [1, 3] {
        let exports = KernelTermExport::machine_export_count();
        let (path, _) =
            super::identity_cast_tests::cast_chain(&root, destination.program_type(), count);
        assert!(matches!(path.value, SpecValue::Shared(_)));
        assert!(path.facts.is_empty());
        assert!(path.obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let SpecValue::Shared(root) = path.value else {
            unreachable!()
        };
        assert_eq!(export(&root), expected);
    }
}

#[test]
fn retained_signedness_casts_match_native_terms_and_boundary_constants() {
    let _session = VerificationSession::enter();
    for (signed, unsigned) in PAIRS {
        for (source, destination) in [(signed, unsigned), (unsigned, signed)] {
            let width = source.format().bits();
            let high = num_bigint::BigInt::from(1u8)
                << (width - u32::from(source.format().is_signed())) as usize;
            let mut leaves = vec![
                OldMachineTerm::var(Variable(995420)),
                OldMachineTerm::opaque_conversion(
                    "cast_boundary",
                    OldMachineTerm::var(Variable(995421)),
                ),
            ];
            for value in [
                num_bigint::BigInt::from(0),
                &high - 1u8,
                if source.format().is_signed() {
                    -high
                } else {
                    1u8.into()
                },
            ] {
                leaves.push(
                    crate::kernel::machine_integer::range::constant_word(source, &value).unwrap(),
                );
            }
            for leaf in leaves {
                let root = KernelTerm::retained_native_machine_operand(source, &leaf);
                check_native_parity(root.clone(), destination);
                let intermediate = shared_machine::cast_signedness(
                    &SpecValue::Shared(root),
                    destination.program_type(),
                )
                .unwrap();
                check_native_parity(intermediate, source);
            }
        }
    }
}

#[test]
fn signed_64_conversion_preserves_existing_extension_spellings() {
    let _session = VerificationSession::enter();
    let variable = OldMachineTerm::var(Variable(995422));
    for native in [
        OldMachineTerm::uint64_from_32(variable.clone()),
        OldMachineTerm::uint64_from_int32(variable.clone()),
        OldMachineTerm::uint64_from_int64(variable),
    ] {
        let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &native);
        check_native_parity(root, MachineIntegerType::Int64);
    }
}

#[test]
fn signedness_producer_leaves_other_cast_boundaries_unchanged() {
    let _session = VerificationSession::enter();
    let native = SpecValue::Native(crate::kernel::test_terms::int32_variable_value(995423));
    let converted = shared_machine::cast_signedness(&native, ProgramType::UInt32).unwrap();
    let expected = crate::kernel::machine_integer::conversion::convert_value(
        native.into_native(),
        MachineIntegerType::UInt32,
    )
    .unwrap();
    assert_eq!(SpecValue::Shared(converted).into_native(), expected);
    let general_call = SpecValue::Shared(crate::kernel::test_terms::word_call(
        MachineIntegerType::Int32,
        "unmigrated_call",
        vec![crate::kernel::test_terms::int32_var(Variable(995426))],
    ));
    // A typed word call is a machine root, which the signedness producer casts.
    assert!(shared_machine::cast_signedness(&general_call, ProgramType::UInt32).is_some());
    let root = KernelTermImport::default().machine(
        MachineIntegerType::Int32,
        &OldMachineTerm::var(Variable(995423)),
    );
    let value = SpecValue::Shared(root);
    for target in [
        ProgramType::Int32,
        ProgramType::UInt8,
        ProgramType::Int64,
        ProgramType::UInt128,
        ProgramType::Bool,
    ] {
        assert!(shared_machine::cast_signedness(&value, target).is_none());
    }
    let wide = SpecValue::Shared(KernelTermImport::default().machine(
        MachineIntegerType::Int128,
        &OldMachineTerm::var(Variable(995424)),
    ));
    assert!(shared_machine::cast_signedness(&wide, ProgramType::UInt128).is_none());
}

mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/signedness_cast_tests.rs");
}

#[test]
fn cast_variable_guards_keep_native_spelling_without_exporting_arithmetic() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{CompareRelation, MachineOperandView as V};
    let _session = VerificationSession::enter();
    for (source, destination) in [PAIRS[2], (PAIRS[2].1, PAIRS[2].0)] {
        let variable = OldMachineTerm::var(Variable(995427));
        let root = KernelTermImport::default().machine(source, &variable);
        let cast =
            shared_machine::cast_signedness(&SpecValue::Shared(root), destination.program_type())
                .unwrap();
        let zero =
            crate::kernel::machine_integer::range::constant_word(destination, &0.into()).unwrap();
        let native =
            crate::kernel::machine_integer::conversion::convert_term(source, destination, variable);
        for relation in [CompareRelation::LessThan, CompareRelation::LessEqual] {
            let exports = KernelTermExport::machine_export_count();
            let actual = condition_for_operand_views(
                destination,
                relation,
                [V::Old(&zero), V::Shared(&cast)],
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(
                actual,
                crate::kernel::StoredConditionTerm::machine_compare(
                    destination,
                    relation,
                    [
                        crate::kernel::MachineOperandView::Old(&zero),
                        crate::kernel::MachineOperandView::Old(&native)
                    ]
                )
            );
        }
    }
}
