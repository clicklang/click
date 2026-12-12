/// Deep conjunctions intern each node once; unrelated facts and long related
/// syntax must not turn strict membership into a scan or quadratic clone.
#[test]
fn written_syntax_and_ordinal_queries_scale_with_input() {
    let mut samples = Vec::new();
    for size in [32, 128, 512] {
        let mut facts = FactPresentation::default();
        for index in 0..size {
            facts.append(atom(&format!("unrelated_{index}")));
        }
        let chain = (0..size).fold(atom("head").as_ref().clone(), |left, index| {
            Proposition::And(
                Box::new(left),
                Box::new(atom(&format!("related_{index}")).as_ref().clone()),
            )
        });
        let (_, work) = crate::persistent::measure_persistent_work(|| {
            facts.append(Arc::new(chain.clone()));
            assert!(facts.has_conjunct(&chain));
        });
        samples.push(work);
        let (_, selected) = crate::persistent::measure_persistent_work(|| {
            assert!(facts.get(size).is_some());
            assert!(facts.get(size + 1).is_none());
        });
        assert!(
            selected <= 2 * (usize::BITS - size.leading_zeros()) as usize + 4,
            "size {size}: {selected}"
        );
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 6 + 512),
        "{samples:?}"
    );
}

/// Presenting one more atomic fact writes one order index: the cost of one
/// insertion into an ordered map of the same size. The unique view shares the
/// occurrence map until an occurrence repeats, and an atomic fact's written
/// membership is its location, so neither is written a second time.
#[test]
fn presenting_an_atomic_fact_writes_one_order_index() {
    for size in [16_i128, 64, 256, 1024] {
        let mut facts = FactPresentation::default();
        let mut reference = crate::persistent::PersistentMap::<i128, Arc<Proposition>>::default();
        for index in 0..size {
            let fact = atom(&format!("unrelated_{index}"));
            facts.append(fact.clone());
            reference = reference.with_inserted(index, fact);
        }
        let before = crate::persistent::persistent_node_allocations();
        let _ = reference.with_inserted(size, atom("next"));
        let one_index = crate::persistent::persistent_node_allocations() - before;
        let before = crate::persistent::persistent_node_allocations();
        facts.append(atom("next"));
        let presented = crate::persistent::persistent_node_allocations() - before;
        assert!(
            presented <= one_index,
            "size {size}: presenting one atomic fact allocated {presented} nodes, \
             one order index {one_index}"
        );
        assert!(facts.contains(&atom("next")) && facts.has_conjunct(&atom("next")));
        assert_eq!(facts.unique_iter().count(), size as usize + 1);
    }
}
