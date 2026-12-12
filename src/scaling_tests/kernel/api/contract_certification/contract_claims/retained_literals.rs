use super::*;

#[test]
fn retained_literal_completion_keys_keep_exact_literals_and_skip_compound_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let literal =
            KernelTermImport::default().machine(format, &OldMachineTerm::uint32_constant(3));
        let mut root = literal.clone();
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Multiply,
                [root, literal.clone()],
            );
        }
        let outcome = |root| FunctionOutcome::Return {
            value: ExecutionValue::from(root).into(),
            state: Box::new(ExecutionState::new()),
        };
        let compound = outcome(root);
        let retained = outcome(literal);
        let native = FunctionOutcome::Return {
            value: ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::uint32_constant(3),
            ))
            .into(),
            state: Box::new(ExecutionState::new()),
        };
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            literal_completion_key(&retained),
            literal_completion_key(&native)
        );
        assert!(literal_completion_key(&retained).is_some());
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                assert!(literal_completion_key(&compound).is_none());
            }
        });
        assert!(work <= size, "{size}: {work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn completion_literal_keys_keep_the_carrier_bits_and_complete_pointer_tag() {
    use std::hash::BuildHasher;

    let state = || Box::new(ExecutionState::new());
    let returned = |value: ProgramValue| FunctionOutcome::Return {
        value: value.into(),
        state: state(),
    };
    let literal = ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
        OldMachineTerm::uint32_constant(7),
    ));
    let native = literal_completion_key(&returned(literal.clone())).unwrap();
    let retained = literal_completion_key(&FunctionOutcome::Return {
        value: ExecutionValue::from(KernelTerm::written_machine_literal(
            MachineIntegerType::UInt32,
            7,
        ))
        .into(),
        state: state(),
    })
    .unwrap();
    let hashes = std::hash::RandomState::new();
    assert_eq!(native.cmp(&retained), std::cmp::Ordering::Equal);
    assert_eq!(hashes.hash_one(&native), hashes.hash_one(&retained));
    assert_ne!(
        Some(&native),
        literal_completion_key(&returned(crate::kernel::test_terms::int32_literal_value(7)))
            .as_ref(),
    );
    assert_ne!(
        Some(&native),
        literal_completion_key(&returned(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::uint32_constant(8))
        )))
        .as_ref(),
    );
    assert_ne!(
        Some(&native),
        literal_completion_key(&FunctionOutcome::Throw {
            value: literal.into(),
            state: state(),
        })
        .as_ref(),
    );

    let pointer = Box::new(Pointer::new(
        Address::symbolic(Variable(998909)),
        ProgramType::Int32Pointer,
    ));
    let key = |kind| {
        literal_completion_key(&returned(ProgramValue::PointerInteger(
            PointerIntegerValue {
                numeric: Box::new(ProgramValue::uint64_literal(7)),
                pointer: pointer.clone(),
                kind,
            },
        )))
        .unwrap()
    };
    assert_ne!(
        key(PointerIntegerKind::Exact),
        key(PointerIntegerKind::Tagged)
    );
}
