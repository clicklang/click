/// Admitting a closed comparison that fails among `size` unrelated bounds on
/// one variable records it as written and gives the reasoning context the
/// decided false. The cost is the fact's own index paths and the constant
/// false's admission, each logarithmic in the unrelated facts; no
/// contradiction among its literals is filed through the order, affine or
/// edge indexes those bounds populate.
#[test]
fn a_closed_comparison_that_fails_is_admitted_in_logarithmic_paths() {
    let mut samples = Vec::new();
    for size in [16_u32, 64, 256, 1024] {
        let root = PureFactStore::from_ordered(&(0..size).map(bound).collect::<Vec<_>>());
        let fact = closed(CompareRelation::Equal, 0, 1, true);
        let before = crate::persistent::persistent_node_allocations();
        let child = root.with_fact(fact.clone());
        let allocated = crate::persistent::persistent_node_allocations() - before;
        assert!(child.contains(&fact) && child.assumptions().is_inconsistent());
        let height = (u32::BITS - size.leading_zeros()) as usize;
        samples.push((size, allocated, height));
    }
    for (size, allocated, height) in samples {
        // Per unit of height: the written fact's membership, order and exact
        // paths (3), its presentation entry (1), and the decided false's
        // exact-propagation, polarity and condition-source admissions (3).
        // Constant: the conflict, its connection, and fixed-size indexes.
        // Admitting the written comparison into the context instead costs
        // 21 per height (152 nodes at size 16).
        assert!(
            allocated <= 7 * height + 16,
            "size {size}: admitting `0 == 1` allocated {allocated} persistent nodes"
        );
    }
}
