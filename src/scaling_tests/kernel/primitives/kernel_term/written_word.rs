use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

#[test]
fn untyped_nested_call_lends_one_slot_with_whole_call_and_sibling_outputs_cold() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = Variable(997550);
    for arity in [2, 64, 1024] {
        let variables =
            || (0..arity).map(|i| OldMachineTerm::Variable(Variable(998000 + i as u64)));
        let large =
            WrittenWordSlot::untyped_call("large".into(), variables().map(WrittenWordSlot::from));
        let g =
            WrittenWordSlot::untyped_call("g".into(), [OldMachineTerm::Variable(x).into(), large]);
        let root = KernelTerm::written_word_call(MachineIntegerType::UInt8, "f".into(), [g]);
        let KernelTermNode::WrittenMachine(KernelWrittenMachine {
            source: WrittenMachineSource::Expression { value, .. },
            ..
        }) = root.node()
        else {
            panic!("written f")
        };
        let WrittenWordInput::Call(f) = value.as_ref() else {
            panic!("outer call")
        };
        let [WrittenWordSlot::Call(g)] = &*f.slots else {
            panic!("untyped g")
        };
        let [
            WrittenWordSlot::Variable(_, x_word),
            WrittenWordSlot::Call(large),
        ] = &*g.slots
        else {
            panic!("ordered arguments of g")
        };
        let assert_cold_calls = || {
            assert!(f.native.get().is_none());
            assert!(g.native.get().is_none());
            assert!(large.native.get().is_none());
            assert!(large.slots.iter().all(
                |slot| matches!(slot, WrittenWordSlot::Variable(_, word) if word.get().is_none())
            ));
        };
        assert_cold_calls();
        assert!(x_word.get().is_none());
        let exports = KernelTermExport::machine_export_count();
        let (name, outer) = MachineOperandView::Shared(&root).word_call().unwrap();
        assert_eq!(name, "f");
        let (children, work) = crate::instrumentation::measure_deterministic_work(|| {
            let (None, name, children) = outer.nested_call(0).unwrap() else {
                panic!("g has no result carrier")
            };
            assert_eq!((name, children.len()), ("g", 2));
            assert!(x_word.get().is_none());
            let (None, selected) = children.argument(0).unwrap() else {
                panic!("bare x")
            };
            assert_eq!(selected.variable(), Some(&x));
            children
        });
        assert_eq!(work, 2);
        assert_cold_calls();
        let (None, name, leaves) = children.nested_call(1).unwrap() else {
            panic!("untyped sibling")
        };
        assert_eq!((name, leaves.len()), ("large", arity));
        assert!(children.nested_call(2).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_cold_calls();

        let call = |name: &str, arguments| OldMachineTerm::PureFunctionApplication {
            name: name.into(),
            arguments,
        };
        let written = call(
            "f",
            vec![call(
                "g",
                vec![
                    OldMachineTerm::Variable(x),
                    call("large", variables().collect()),
                ],
            )],
        );
        assert_eq!(
            root.scalar_storage_key(),
            ScalarStorageKey::native(&written)
        );
        assert_cold_calls();
        assert_eq!(root.retained_machine_input(), Some(&written));
        assert!(f.native.get().is_some());
    }
}
