use super::*;

/// Each type in a cycle is owned through two fields. Both seeds' owners
/// share a single traversal of each edge.
#[test]
fn transitive_payload_owners_visit_each_owning_edge_once() {
    let id = a::TypeDeclId::from_usize;
    for count in [16, 64, 256] {
        let mut owners = BTreeMap::new();
        for i in 0..count {
            owners.insert(id(i), vec![id((i + 1) % count), id((i + 2) % count)]);
        }
        owners.insert(id(count), vec![id(count + 1)]);
        let seeds = BTreeMap::from([(id(0), ()), (id(count / 2), ())]);
        let (found, work) =
            crate::instrumentation::measure_deterministic_work(|| owned_through(seeds, &owners));
        assert_eq!(
            found.into_keys().collect::<Vec<_>>(),
            (0..count).map(id).collect::<Vec<_>>()
        );
        assert_eq!(work, 2 * count);
    }
}
