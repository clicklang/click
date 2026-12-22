// Scaling tests of src/surface/validation/constructor_inference.rs.
use super::*;

#[test]
fn machine_context_resolves_only_the_selected_calls_and_restores_shadowed_types() {
    use SyntaxTerm as T;
    let _session = crate::kernel::VerificationSession::enter();
    let word = ClickType::Program(InterfaceType::UInt32);
    let byte = ClickType::Program(InterfaceType::UInt8);
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        // A generic function needs no unrelated generic datatype.
        let mut types = ConstructorTypes::new([], [], [], []);
        let signature = || Signature {
            type_parameters: vec!["T".into()],
            parameters: vec![ClickType::Parameter("T".into())],
            result: Some(ClickType::Parameter("T".into())),
        };
        types.functions.insert("id".into(), signature());
        for index in 0..size {
            types.functions.insert(format!("other{index}"), signature());
        }
        types.enter_declaration([("x".into(), byte.clone()), ("y".into(), word.clone())]);
        let cost = |width| {
            let mut sum = T::IntegerLiteral("4294967295".into());
            for _ in 0..width {
                let call = T::Call {
                    name: "id".into(),
                    arguments: vec![T::Binding("x".into())],
                };
                sum = T::Add(Box::new(sum), Box::new(call));
            }
            let value = T::Let {
                name: "x".into(),
                click_type: Some(word.clone()),
                value: Box::new(T::Binding("y".into())),
                body: Box::new(sum),
            };
            let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
                types.binding_calculation(value, &word)
            });
            assert!(matches!(
                result,
                Ok(T::MachineContext(InterfaceType::UInt32, _))
            ));
            assert_eq!(
                types.binding_type(&T::Binding("x".into())),
                Some(byte.clone())
            );
            cost
        };
        costs.push((cost(4), cost(size)));
    }
    for pair in costs.windows(2) {
        let [(small, cost), (next, larger)] = pair else {
            unreachable!()
        };
        assert_eq!(small, next);
        assert!(cost < larger && *larger <= 5 * cost, "{costs:?}");
    }
}
