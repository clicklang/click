use super::*;

#[test]
fn call_payload_selection_skips_fold_syntax() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let relation = CompareRelation::LessThan;
    let accumulator = Variable(1_006_681);
    let item = Variable(1_006_682);
    let compare = |format, left| {
        let root = KernelTerm::boolean_comparison_raw(
            format,
            relation,
            [left, KernelTerm::written_machine_literal(format, 7)],
        );
        Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), true)
    };

    let work = [4, 16, 64].map(|size| {
        let mut body = KernelTerm::variable(KernelFoldIndex::Int32.ty(), accumulator);
        for i in 0..size {
            body = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [body, KernelTerm::int32_literal(i)],
            );
        }
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            accumulator,
            item,
            [
                KernelTerm::int32_literal(0),
                KernelTerm::int32_literal(2),
                KernelTerm::int32_literal(1),
                body,
            ],
        )
        .unwrap()
        .into_term();
        let proposition = compare(format, fold);
        let exports = KernelTermExport::machine_export_count();
        let (key, work) = crate::instrumentation::measure_deterministic_work(|| {
            call_payload_identity_key(&proposition)
        });
        assert!(key.is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let Proposition::ConditionIs(stored, _) = proposition else {
            panic!("stored fold comparison");
        };
        assert!(stored.root().unwrap().cached_predicate_operands().is_none());
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");

    let count_format = MachineIntegerType::UInt64;
    let application = SharedPureApplication::intern("selected_slice".into(), vec![]);
    let count = KernelTerm::owned_written_machine_operand(
        count_format,
        OldMachineTerm::PureApplicationCount(application),
    );
    assert!(call_payload_identity_key(&compare(count_format, count.clone())).is_none());
    let Some(WrittenWordSlot::Count(_, written)) = count.node().written_word_slot() else {
        panic!("written count slot");
    };
    assert!(written.get().is_none());

    let call = OldMachineTerm::ClickFunctionApplication {
        name: "written_call".into(),
        arguments: vec![PureFunctionArgument::Value(ProgramValue::Void)],
        declared: crate::kernel::DeclaredResultType::int32(),
    };
    let call_root = KernelTerm::written_machine_operand(format, &call);
    let comparison = compare(format, call_root.clone());
    let expected = [call_root, KernelTerm::written_machine_literal(format, 7)]
        .each_ref()
        .map(|root| ScalarOperandKey::for_format(format, MachineOperandView::Shared(root)));
    assert_eq!(
        call_payload_identity_key(&comparison),
        Some(CallPayloadKey::Machine(
            format,
            relation as u8,
            true,
            expected
        )),
    );
}
