use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms as roots;

const PAIRS: [(MachineIntegerType, MachineIntegerType); 4] = [
    (MachineIntegerType::Int8, MachineIntegerType::UInt8),
    (MachineIntegerType::Int16, MachineIntegerType::UInt16),
    (MachineIntegerType::Int32, MachineIntegerType::UInt32),
    (MachineIntegerType::Int64, MachineIntegerType::UInt64),
];

pub(super) fn check_native_parity(root: KernelTerm, destination: MachineIntegerType) {
    // Ask for each program result separately. A call argument can
    // retain the same producer without constructing a program value.
    let export = |root: &KernelTerm| {
        let crate::kernel::KernelType::Program(ty) = root.ty() else {
            panic!("machine result")
        };
        let format = MachineIntegerType::from_program_type(*ty).expect("integer format");
        KernelTermExport::machine_program_value(format, root).unwrap()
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
            let variable = roots::machine_variable(source, Variable(995420));
            let opaque = KernelTerm::written_word_call(
                source,
                "cast_boundary".into(),
                [
                    crate::kernel::WrittenWordSlot::rewritten_argument(roots::machine_variable(
                        source,
                        Variable(995421),
                    ))
                    .unwrap(),
                ],
            );
            let maximum = source.format().mask() >> u32::from(source.format().is_signed());
            for root in [
                variable,
                opaque,
                roots::machine_literal(source, 0),
                roots::machine_literal(source, maximum),
                roots::machine_literal(
                    source,
                    if source.format().is_signed() {
                        maximum + 1
                    } else {
                        1
                    },
                ),
            ] {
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
    use crate::kernel::MachineCastSpelling::*;
    for spelling in [UInt64From32, UInt64FromInt32, UInt64FromInt64] {
        let root = roots::legacy_cast(spelling, roots::int32_variable(995422));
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
    let root = roots::machine_variable(MachineIntegerType::Int32, Variable(995423));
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
    let wide = SpecValue::Shared(roots::machine_variable(
        MachineIntegerType::Int128,
        Variable(995424),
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
        let root = roots::machine_variable(source, Variable(995427));
        let expected = roots::machine_cast(source, destination, root.clone());
        let cast =
            shared_machine::cast_signedness(&SpecValue::Shared(root), destination.program_type())
                .unwrap();
        let zero = roots::machine_literal(destination, 0);
        for relation in [CompareRelation::LessThan, CompareRelation::LessEqual] {
            let exports = KernelTermExport::machine_export_count();
            let actual = condition_for_operand_views(
                destination,
                relation,
                [V::Shared(&zero), V::Shared(&cast)],
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(
                actual,
                crate::kernel::StoredConditionTerm::machine_compare(
                    destination,
                    relation,
                    [
                        crate::kernel::MachineOperandView::Shared(&zero),
                        crate::kernel::MachineOperandView::Shared(&expected)
                    ]
                )
            );
        }
    }
}
