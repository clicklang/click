use super::*;

/// A constructor selects just the matches waiting for that scrutinee.
/// Registering one more pointer or reusing a match never walks its peers.
#[test]
fn pointer_match_selection_is_indexed_by_the_scrutinee() {
    use crate::instrumentation::measure_deterministic_work as measure;
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, KernelMatch,
    };
    let samples = [16u64, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::UInt8.slice().ptr();
        let mut input = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let [binding, field] = [985_663, 985_664].map(|id| match_pointer(ty, id));
        let mut graph = TermClasses::default();
        let (last, register) = measure(|| {
            let mut last = None;
            for i in 0..size {
                input.node = AlgebraicTermNode::Variable(Variable(986_000 + i));
                let scrutinee = KernelTermImport::default().algebraic(&input);
                let result = pointer_arm(scrutinee, &binding, &binding);
                value_node(&mut graph, &result);
                last = Some(result);
            }
            last.unwrap()
        });
        let witness = AlgebraicTerm {
            algebraic_type: input.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(
                    field.clone(),
                ))],
            },
        };
        let result = last.pointer_payload().unwrap().export().unwrap();
        assert!(!graph.pointer_values_equal(&result, &field));
        let (changed, select) = measure(|| {
            graph.add_algebraic_equality(
                AlgebraicOperand::Written(&input),
                AlgebraicOperand::Written(&witness),
            )
        });
        assert!(changed);
        let (equal, warm) = measure(|| graph.pointer_values_equal(&result, &field));
        assert!(equal);
        (register, select, warm)
    });
    for [(r, s, w), (register, select, warm)] in samples.array_windows() {
        assert!(*r > 0 && *register <= 5 * r, "{samples:?}");
        assert_eq!(s, select, "{samples:?}");
        assert_eq!(w, warm, "{samples:?}");
    }
}

/// Every level uses the previous open expression twice. Expanding the
/// written occurrences would make the tree exponential. Closure instead
/// changes one shared signature at each affected level.
#[test]
fn scoped_registration_and_substitution_follow_the_shared_body() {
    use crate::instrumentation::measure_deterministic_work as measure;
    let samples = [16usize, 64, 256].map(|depth| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = TermClasses::default();
        let [x, y] = [985_610, 985_611].map(integer_variable);
        let [a, b] = [&x, &y].map(|free| {
            let mut body = integer_add(integer_variable(1), free.clone());
            for _ in 0..depth {
                body = integer_add(body.clone(), body);
            }
            fold([1, 2], body)
        });
        let ([p, q], register) = measure(|| [&a, &b].map(|v| value_node(&mut graph, v).0));
        assert_ne!(graph.root(p), graph.root(q));
        let [left, right] = [&x, &y].map(|v| value_node(&mut graph, v).0);
        let (_, merge) = measure(|| graph.join(MergeRule::IntegerEquality, (left, right)));
        assert_eq!(graph.root(p), graph.root(q));
        let (_, warm) = measure(|| value_node(&mut graph, &a));
        (register, merge, warm)
    });
    for [(r, m, w), (register, merge, warm)] in samples.array_windows() {
        assert!(*r > 0 && *register <= 5 * r, "{samples:?}");
        assert!(*m > 0 && *merge <= 5 * m, "{samples:?}");
        assert_eq!(warm, w, "{samples:?}");
    }
}

/// The width is shared in a pointer field. Walk each child once per
/// lexical frame, even when both sides refer to the same local item.
#[test]
fn pointer_widths_share_the_scoped_expression_memo() {
    use crate::instrumentation::measure_deterministic_work as measure;
    let samples = [16usize, 64, 256].map(|depth| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = TermClasses::default();
        let [x, y] = [985_612, 985_613].map(int32_variable);
        let mut width = int32_variable(9);
        for _ in 0..depth {
            width = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::BitwiseOr,
                [width.clone(), width],
            );
        }
        let folds = [&x, &y].map(|v| fold_over_pointer(9, &width, v));
        let ([p, q], register) = measure(|| folds.each_ref().map(|v| value_node(&mut graph, v).0));
        assert_ne!(graph.root(p), graph.root(q));
        let [left, right] = [&x, &y].map(|v| value_node(&mut graph, v).0);
        let (_, merge) = measure(|| graph.join(MergeRule::MachineEquality, (left, right)));
        assert_eq!(graph.root(p), graph.root(q));
        let (_, warm) = measure(|| value_node(&mut graph, &folds[0]));
        (register, merge, warm)
    });
    for [(r, m, w), (register, merge, warm)] in samples.array_windows() {
        assert!(*r > 0 && *register <= 5 * r, "{samples:?}");
        assert_eq!(m, merge, "{samples:?}");
        assert_eq!(w, warm, "{samples:?}");
    }
}
