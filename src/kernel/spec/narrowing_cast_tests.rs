use super::signedness_cast_tests::check_native_parity;
use super::*;
use crate::kernel::VerificationSession;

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
fn retained_narrowing_casts_match_native_terms_at_every_supported_width() {
    let _session = VerificationSession::enter();
    for source in FORMATS {
        for destination in FORMATS {
            if source.format().bits() <= destination.format().bits() {
                continue;
            }
            let variable = OldMachineTerm::var(Variable(995440));
            let one =
                crate::kernel::machine_integer::range::constant_word(source, &1.into()).unwrap();
            let high = num_bigint::BigInt::from(1u8)
                << (source.format().bits() - u32::from(source.format().is_signed())) as usize;
            let mut operands = vec![
                variable.clone(),
                OldMachineTerm::opaque_conversion("narrow_boundary", variable.clone()),
                OldMachineTerm::written_binary(source, MachineBinaryOp::Add, variable.clone(), one),
            ];
            for value in [
                0.into(),
                &high - 1u8,
                if source.format().is_signed() {
                    -high
                } else {
                    1u8.into()
                },
            ] {
                operands.push(
                    crate::kernel::machine_integer::range::constant_word(source, &value).unwrap(),
                );
            }
            // Narrow an existing conversion, including a widening or a sign
            // pair: preserve the native constructor's exact composition rule.
            for original in FORMATS {
                operands.push(crate::kernel::machine_integer::conversion::convert_term(
                    original,
                    source,
                    variable.clone(),
                ));
            }
            for operand in operands {
                let root =
                    KernelTerm::retained_machine_operand(source, MachineOperandView::Old(&operand));
                check_native_parity(root, destination);
            }
        }
    }
}

#[test]
fn narrowing_producer_keeps_other_boundaries_outside_its_slice() {
    let _session = VerificationSession::enter();
    let native = SpecValue::Native(crate::kernel::test_terms::int32_variable_value(995441));
    let converted = shared_machine::cast_narrowing(&native, ProgramType::Int8).unwrap();
    let expected = crate::kernel::machine_integer::conversion::convert_value(
        native.into_native(),
        MachineIntegerType::Int8,
    )
    .unwrap();
    assert_eq!(SpecValue::Shared(converted).into_native(), expected);
    let root = KernelTermImport::default().machine(
        MachineIntegerType::Int32,
        &OldMachineTerm::var(Variable(995441)),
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
