use super::*;

/// Each type in a cycle is owned through two fields. All paths back
/// to the same destructor share a single traversal of each edge.
#[test]
fn transitive_enum_cleanup_visits_each_owning_edge_once() {
    let id = a::TypeDeclId::from_usize;
    for count in [16, 64, 256] {
        let mut owners = BTreeMap::new();
        for i in 0..count {
            owners.insert(id(i), vec![id((i + 1) % count), id((i + 2) % count)]);
        }
        owners.insert(id(count), vec![id(count + 1)]);
        let explicit = BTreeSet::from([id(0), id(count / 2)]);
        let (found, work) =
            crate::instrumentation::measure_deterministic_work(|| owning_types(&explicit, owners));
        assert_eq!(found, (0..count).map(id).collect());
        assert_eq!(work, 2 * count);
    }
}
