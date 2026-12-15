use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms as roots;

const FORMATS: [MachineIntegerType; 8] = [
    MachineIntegerType::Int8,
    MachineIntegerType::UInt8,
    MachineIntegerType::Int16,
    MachineIntegerType::UInt16,
    MachineIntegerType::Int32,
    MachineIntegerType::UInt32,
    MachineIntegerType::Int64,
    MachineIntegerType::UInt64,
];

#[test]
fn retained_narrowing_casts_keep_width_spelling_and_low_bits() {
    use crate::kernel::MachineCastSpelling::UInt32From64;
    use MachineIntegerType::{Int32, UInt64};
    let _session = VerificationSession::enter();
    for source in FORMATS {
        for destination in FORMATS {
            let width = source.format().bits();
            let target = destination.format().bits();
            if width <= target {
                continue;
            }
            let check = |operand: KernelTerm, expected: KernelTerm| {
                for count in [1, 3] {
                    let exports = KernelTermExport::machine_export_count();
                    let (path, _) = super::identity_cast_tests::cast_chain(
                        &operand,
                        destination.program_type(),
                        count,
                    );
                    assert!(path.facts.is_empty());
                    assert!(path.obligations.is_empty());
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    let SpecValue::Shared(actual) = path.value else {
                        panic!("retained narrowing")
                    };
                    assert_eq!(
                        actual, expected,
                        "{source:?} to {destination:?} of {operand:?}"
                    );
                }
            };
            let variable = roots::machine_variable(source, Variable(995440));
            let opaque = |format| {
                KernelTerm::written_word_call(
                    format,
                    "narrow_boundary".into(),
                    [
                        crate::kernel::WrittenWordSlot::rewritten_argument(variable.clone())
                            .unwrap(),
                    ],
                )
            };
            let sum = roots::binary(
                source,
                MachineBinaryOp::Add,
                variable.clone(),
                roots::machine_literal(source, 1),
            );
            let low = |word: KernelTerm| {
                roots::legacy_cast(UInt32From64, word.with_machine_observation_type(UInt64))
                    .with_machine_observation_type(destination)
            };
            let narrowed = |word: KernelTerm| {
                if target == 32 {
                    low(word)
                } else {
                    roots::machine_cast(source, destination, word)
                }
            };
            check(variable.clone(), narrowed(variable.clone()));
            // The low-word operand carries the unsigned call spelling.
            let carrier = if target == 32 { UInt64 } else { source };
            check(opaque(source), narrowed(opaque(carrier)));
            // The low word of unsigned addition distributes over a trailing literal.
            let expected_sum = if source == UInt64 && target == 32 {
                roots::int32_add(
                    low(variable.clone()).with_machine_observation_type(Int32),
                    roots::int32_literal(1),
                )
                .with_machine_observation_type(destination)
            } else {
                narrowed(sum.clone())
            };
            check(sum, expected_sum);
            let maximum = source.format().mask() >> u32::from(source.format().is_signed());
            for bits in [
                0,
                maximum,
                if source.format().is_signed() {
                    maximum + 1
                } else {
                    1
                },
            ] {
                check(
                    roots::machine_literal(source, bits),
                    roots::machine_literal(destination, bits & destination.format().mask()),
                );
            }
            for original in FORMATS {
                let input = roots::machine_variable(original, Variable(995440));
                let intermediate = if original == source {
                    input.clone()
                } else {
                    shared_machine::cast_in_evaluation(
                        &SpecValue::Shared(input.clone()),
                        source.program_type(),
                        true,
                    )
                    .unwrap()
                };
                // A low word cancels a 32-bit extension. A narrowing through
                // two 32-bit carriers composes at the original format.
                let expected = if target == 32 && original.format().bits() == 32 {
                    input.with_machine_observation_type(destination)
                } else if width <= 32 && original.format().bits() <= 32 {
                    if original == destination {
                        input
                    } else {
                        roots::machine_cast(original, destination, input)
                    }
                } else {
                    narrowed(intermediate.clone())
                };
                check(intermediate, expected);
            }
        }
    }
}

#[test]
fn narrowing_producer_keeps_other_boundaries_outside_its_slice() {
    let _session = VerificationSession::enter();
    let native = SpecValue::Native(crate::kernel::test_terms::int32_variable_value(995441));
    let converted = shared_machine::cast_narrowing(&native, ProgramType::Int8).unwrap();
    let root = roots::int32_variable(995441);
    assert_eq!(
        converted,
        roots::machine_cast(
            MachineIntegerType::Int32,
            MachineIntegerType::Int8,
            root.clone()
        )
    );
    for target in [
        ProgramType::Int64,
        ProgramType::UInt64,
        ProgramType::Int32,
        ProgramType::UInt32,
        ProgramType::Int128,
        ProgramType::Bool,
    ] {
        assert!(shared_machine::cast_narrowing(&SpecValue::Shared(root.clone()), target).is_none());
    }
    let call = crate::kernel::test_terms::word_call(
        MachineIntegerType::Int32,
        "unmigrated_narrow",
        vec![crate::kernel::test_terms::int32_var(Variable(995441))],
    );
    // A typed word call is a machine root, which the narrowing producer casts.
    assert!(shared_machine::cast_narrowing(&SpecValue::Shared(call), ProgramType::Int8).is_some());
}

mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/narrowing_cast_tests.rs");
}
