// Deterministic work for pointer-valued pure-call congruence.
use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn nested_pointer_call_registration_and_late_merges_scale_with_selected_dag() {
    let _session = VerificationSession::enter();
    let samples = [4, 16, 64, 256].map(|depth| {
        let build = |mut p| {
            for _ in 0..depth {
                p = call("next", vec![pointer_argument(p)]);
            }
            p
        };
        let p = Address::symbolic(Variable(100));
        let q = Address::symbolic(Variable(101));
        let (a, b) = (build(p.clone()), build(q.clone()));
        let (((), work), maps) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut graph = EqualityGraph::default();
                assert!(!graph.are_equal(&a, &b));
                equal_pointer_arguments(&mut graph, &p, &q);
                assert!(graph.are_equal(&a, &b));
            })
        });
        (work, maps)
    });
    assert!(
        samples
            .windows(2)
            .all(|p| p[1].0 <= p[0].0 * 5 && p[1].1 <= p[0].1 * 6),
        "{samples:?}"
    );
}

#[test]
fn pointer_call_queries_do_not_scan_unrelated_facts() {
    let _session = VerificationSession::enter();
    let samples = [16, 64, 256, 1024].map(|size| {
        let mut graph = EqualityGraph::default();
        for id in 0..size {
            graph.add_int32_equality(&word(1000 + 2 * id), &word(1001 + 2 * id));
        }
        let (p, q) = (
            Address::symbolic(Variable(100)),
            Address::symbolic(Variable(101)),
        );
        equal_pointer_arguments(&mut graph, &p, &q);
        crate::instrumentation::measure_deterministic_work(|| {
            assert!(graph.are_equal(
                &call("select", vec![pointer_argument(p)]),
                &call("select", vec![pointer_argument(q)])
            ));
        })
        .1
    });
    assert!(samples.windows(2).all(|p| p[1] <= p[0] * 2), "{samples:?}");
}

/// Repeating a pointer call query should not reread all its operands.
/// A fork reuses the registration but still follows its own late merges.
#[test]
fn pointer_call_queries_share_registered_operands() {
    let _session = VerificationSession::enter();
    let samples = [2_u64, 8, 32, 128].map(|size| {
        let address = |i| Address::symbolic(Variable(986_000 + i));
        let lookup = |first| {
            let arguments = std::iter::once(first)
                .chain((1..size).map(address))
                .map(pointer_argument)
                .collect();
            call("lookup", arguments)
        };
        let (p, q) = (address(0), address(size));
        let (left, right) = (lookup(p.clone()), lookup(q.clone()));
        let graph = EqualityGraph::default();
        let a = graph.register_address(&left);
        let b = graph.register_address(&right);
        let id = graph.address_class(a);
        assert_ne!(graph.address_class(b), id);
        let mut branch = graph.clone();
        let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
            let address = branch.register_address(&left);
            branch.address_class(address)
        });
        assert_eq!(again, id);
        equal_pointer_arguments(&mut branch, &p, &q);
        assert_eq!(branch.address_class(a), branch.address_class(b));
        assert_ne!(graph.address_class(a), graph.address_class(b));
        work
    });
    assert!(
        samples.iter().all(|cost| *cost <= 2 * samples[0]),
        "{samples:?}"
    );
}
