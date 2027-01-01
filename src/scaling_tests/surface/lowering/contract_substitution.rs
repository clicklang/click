#[test]
fn substituting_a_symbolic_pointer_retains_each_resolved_step_once() {
    use crate::kernel::{BindingName, LayoutOffset};
    let pointer = SyntaxTerm::Call {
        name: "element".into(),
        arguments: vec![].into(),
    };
    let name = BindingName::from("p");
    let replacements = BTreeMap::from([(name.clone(), pointer.clone())]);
    let costs = [16, 64, 256].map(|n| {
        let mut address = ProgramExpression::Variable(name.clone());
        for i in 0..n {
            address = ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(address),
                bytes: LayoutOffset::Bytes(i),
            };
        }
        let source = SyntaxTerm::ProgramExpression(ProgramExpression::Load(Box::new(address)));
        let (substituted, work) = crate::instrumentation::measure_deterministic_work(|| {
            substitute_contract_expression(&source, &replacements).unwrap()
        });
        let SyntaxTerm::CUnary {
            op: CUnaryOp::Load,
            operand,
        } = &substituted
        else {
            panic!("lost the read");
        };
        let mut base = operand.as_ref();
        for expected in (0..n).rev() {
            let SyntaxTerm::CUnary {
                op: CUnaryOp::PointerOffsetBytes(LayoutOffset::Bytes(bytes)),
                operand,
            } = base
            else {
                panic!("lost the offset at {expected}");
            };
            assert_eq!(*bytes, expected);
            base = operand;
        }
        assert_eq!(base, &pointer);
        assert!(work >= n as usize);
        work
    });
    assert!(costs.windows(2).all(|p| p[1] <= 5 * p[0]), "{costs:?}");
}
