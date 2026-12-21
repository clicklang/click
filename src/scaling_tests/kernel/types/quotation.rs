use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::kernel::equality_graph::EqualityGraph;
use crate::kernel::{AlgebraicTerm, AlgebraicTermNode, AlgebraicType, VerificationSession};

fn quote(key: Ty) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: AlgebraicType::type_value(),
        node: AlgebraicTermNode::TypeValue(key),
    }
}

#[test]
fn quoting_and_comparing_shared_arguments_visits_distinct_nodes() {
    let samples = [16, 64, 256].map(|depth| {
        let _session = VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let nested = |mut child: Ty| {
            for _ in 0..depth {
                child = Ty::application("Pair".into(), vec![child.clone(), child]);
            }
            child
        };
        let t = Ty::Parameter("T".into());
        let u = Ty::Parameter("U".into());
        let left = nested(t.clone());
        let right = nested(u.clone());
        let (_, compare) = measure_deterministic_work(|| {
            assert_eq!(left.quoted_equality(&right), None);
        });
        let (_, register) = measure_deterministic_work(|| {
            assert!(!graph.are_algebraic_equal(&quote(left.clone()), &quote(right.clone())));
        });
        // A late equality propagates through the same applications. Each of
        // the two fields of Pair refers to the same node at the next depth.
        let (_, join) = measure_deterministic_work(|| {
            graph.add_algebraic_equality(&quote(t), &quote(u));
        });
        let (_, hit) = measure_deterministic_work(|| {
            assert!(graph.are_algebraic_equal(&quote(left), &quote(right)));
        });
        assert!(hit < register, "hit {hit}, register {register}");
        [compare, register, join]
    });
    assert!(
        samples
            .windows(2)
            .all(|w| (0..3).all(|i| { w[0][i] > 0 && w[1][i] <= 5 * w[0][i] })),
        "{samples:?}"
    );
}

#[test]
fn selecting_type_equalities_does_not_walk_the_class() {
    let samples = [16, 64, 256].map(|size| {
        let _session = VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let parameter = |i| quote(Ty::Parameter(format!("T{i:03}")));
        for i in 0..size {
            graph.add_algebraic_equality(&parameter(i), &parameter(i + 1));
            graph.add_algebraic_equality(&parameter(1000 + 2 * i), &parameter(1001 + 2 * i));
        }
        let start = parameter(0);
        let end = parameter(size);
        let miss = parameter(1000);
        let (_, lookup) = measure_deterministic_work(|| {
            assert!(graph.are_algebraic_equal(&start, &end));
            assert!(!graph.are_algebraic_equal(&start, &miss));
        });
        let mut branch = graph.clone();
        branch.add_algebraic_equality(&end, &miss);
        assert!(branch.are_algebraic_equal(&start, &miss));
        assert!(!graph.are_algebraic_equal(&start, &miss));
        lookup
    });
    assert!(
        samples.windows(2).all(|w| w[0] > 0 && w[0] == w[1]),
        "{samples:?}"
    );
}
