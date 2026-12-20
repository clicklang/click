use super::*;

#[test]
fn callback_qualification_identity_is_exact_at_every_position_and_arity() {
    let mut seen = std::collections::BTreeSet::new();
    for arity in 0..=13 {
        // Enumerate every qualification combination, including the highest
        // supported arity: neither a high bit nor leading zero is lost.
        for mask in 0..(1usize << (arity + 1)) {
            let parameters = (0..arity)
                .map(|index| (ProgramType::Int8.ptr(), mask & (1 << (index + 1)) != 0))
                .collect::<Vec<_>>();
            let key = ProgramType::qualified_function_pointer_signature(
                ProgramType::Int8.ptr(),
                mask & 1 != 0,
                &parameters,
            );
            assert_ne!(key, CallbackSignature::UNSPECIFIED);
            let parts = key.parts().unwrap();
            assert_eq!(parts.result, (ProgramType::Int8.ptr(), mask & 1 != 0));
            assert_eq!(parts.parameters, parameters);
            assert_eq!(parts.exceptional, crate::kernel::ExceptionalSignature::None);
            assert!(seen.insert(key), "collision at arity {arity}, mask {mask}");
        }
    }
    assert_eq!(
        ProgramType::qualified_function_pointer_signature(
            ProgramType::Int8.ptr(),
            true,
            &[(ProgramType::Int8.ptr(), true); 14]
        ),
        CallbackSignature::UNSPECIFIED
    );
    assert_eq!(
        ProgramType::qualified_function_pointer_signature(ProgramType::Int32, true, &[]),
        CallbackSignature::UNSPECIFIED
    );
    assert_eq!(
        ProgramType::qualified_function_pointer_signature(
            ProgramType::Void,
            false,
            &[(ProgramType::Int32, true)]
        ),
        CallbackSignature::UNSPECIFIED
    );
    assert!(std::mem::size_of::<ProgramType>() <= 16);
}

#[test]
fn callback_signature_codes_cannot_overlap_adjacent_types() {
    assert_ne!(
        ProgramType::function_pointer_signature(ProgramType::UInt64.ptr(), &[ProgramType::UInt8]),
        ProgramType::function_pointer_signature(ProgramType::Void, &[ProgramType::UInt32]),
    );
    let types = [
        ProgramType::Bool,
        ProgramType::Void,
        ProgramType::Int32,
        ProgramType::UInt8,
        ProgramType::UInt32,
        ProgramType::Int32.ptr(),
        ProgramType::UInt8.ptr(),
        ProgramType::Int32.ptr().ptr(),
        ProgramType::UInt8.ptr().ptr(),
        ProgramType::Int8,
        ProgramType::Int16,
        ProgramType::UInt16,
        ProgramType::Int64,
        ProgramType::UInt64,
        ProgramType::Int8.ptr(),
        ProgramType::Int16.ptr(),
        ProgramType::UInt16.ptr(),
        ProgramType::UInt32.ptr(),
        ProgramType::Int64.ptr(),
        ProgramType::UInt64.ptr(),
        ProgramType::Float32,
        ProgramType::Float64,
        ProgramType::Void.ptr(),
    ];
    let mut seen = std::collections::BTreeSet::new();
    let mut check = |result, parameters: &[ProgramType]| {
        let signature = ProgramType::function_pointer_signature(result, parameters);
        assert!(seen.insert(signature));
        let parts = signature.parts().unwrap();
        assert_eq!(parts.result, (result, false));
        assert!(
            parts
                .parameters
                .iter()
                .copied()
                .eq(parameters.iter().map(|&ty| (ty, false)))
        );
    };
    for result in types {
        check(result, &[]);
        for first in types {
            check(result, &[first]);
            for second in types {
                check(result, &[first, second]);
            }
        }
    }
    for arity in 0..=13 {
        let parameters = vec![ProgramType::Void.ptr(); arity];
        let signature =
            ProgramType::function_pointer_signature(ProgramType::Void.ptr(), &parameters);
        assert_ne!(signature, CallbackSignature::UNSPECIFIED);
        if arity > 2 {
            assert!(seen.insert(signature));
        }
    }
    assert_eq!(
        ProgramType::function_pointer_signature(ProgramType::Void, &[ProgramType::Int32; 14]),
        CallbackSignature::UNSPECIFIED
    );
}

/// Whether a function may throw is part of its contract, not of its pointer
/// type: a C pointer type cannot say. Refinement reads it: a function that
/// never throws implements a contract that may, and not the reverse.
#[test]
fn exceptional_outcome_is_part_of_the_contract_not_the_pointer_type() {
    let ordinary = program_function(
        ProgramType::Int32,
        "ordinary",
        vec![program_parameter("value", ProgramType::Int32)],
        program_return(crate::kernel::program_expression::variable("value")),
    );
    let exceptional = ordinary.clone().with_int32_exceptional_outcome();

    assert_eq!(
        ordinary.function_pointer_type(),
        exceptional.function_pointer_type()
    );
    assert!(
        !ordinary
            .contract_interface()
            .exactly_matches(exceptional.contract_interface())
    );
    assert!(
        !ordinary
            .contract_interface()
            .has_compatible_signature_and_composite_vocabulary(exceptional.contract_interface())
    );
    assert!(
        exceptional
            .contract_interface()
            .has_compatible_signature_and_composite_vocabulary(ordinary.contract_interface())
    );
}
