use super::*;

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
