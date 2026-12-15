use super::signedness_cast_tests::check_native_parity;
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
fn retained_widening_casts_match_native_terms_at_every_supported_width() {
    let _session = VerificationSession::enter();
    for source in FORMATS {
        for destination in FORMATS {
            if source.format().bits() >= destination.format().bits() {
                continue;
            }
            let variable = roots::machine_variable(source, Variable(995430));
            let maximum = source.format().mask() >> u32::from(source.format().is_signed());
            let mut operands = vec![
                variable.clone(),
                KernelTerm::written_word_call(
                    source,
                    "widen_boundary".into(),
                    [
                        crate::kernel::WrittenWordSlot::rewritten_argument(variable.clone())
                            .unwrap(),
                    ],
                ),
                roots::binary(
                    source,
                    MachineBinaryOp::Add,
                    variable,
                    roots::machine_literal(source, 1),
                ),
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
            ];
            // Widen an existing conversion, including a narrowing or a sign
            // pair: preserve the native constructor's exact composition rule.
            for original in FORMATS {
                operands.push(roots::convert(
                    original,
                    source,
                    roots::machine_variable(original, Variable(995430)),
                ));
            }
            for root in operands {
                check_native_parity(root, destination);
            }
        }
    }
}

#[test]
fn widening_producer_keeps_other_boundaries_outside_its_slice() {
    let _session = VerificationSession::enter();
    let native = SpecValue::Native(crate::kernel::test_terms::int32_variable_value(995431));
    let converted = shared_machine::cast_widening(&native, ProgramType::Int64).unwrap();
    let expected = crate::kernel::machine_integer::conversion::convert_value(
        native.into_native(),
        MachineIntegerType::Int64,
    )
    .unwrap();
    assert_eq!(SpecValue::Shared(converted).into_native(), expected);
    let root = roots::machine_variable(MachineIntegerType::Int32, Variable(995431));
    for target in [
        ProgramType::Int8,
        ProgramType::UInt16,
        ProgramType::Int32,
        ProgramType::UInt32,
        ProgramType::Int128,
        ProgramType::Bool,
    ] {
        assert!(shared_machine::cast_widening(&SpecValue::Shared(root.clone()), target).is_none());
    }
    let call = crate::kernel::test_terms::word_call(
        MachineIntegerType::Int32,
        "unmigrated_widen",
        vec![crate::kernel::test_terms::int32_var(Variable(995431))],
    );
    // A typed word call is a machine root, which the widening producer casts.
    assert!(shared_machine::cast_widening(&SpecValue::Shared(call), ProgramType::Int64).is_some());
}

mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/widening_cast_tests.rs");
}
