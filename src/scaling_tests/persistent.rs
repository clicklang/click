use super::*;

#[test]
fn updates_reuse_exclusive_nodes() {
    for size in [16, 64, 256, 1024] {
        let start = persistent_node_allocations();
        let mut map: PersistentMap<_, _> = (0..size).map(|k| (k, k)).collect();
        assert_eq!(persistent_node_allocations() - start, size);
        let start = persistent_node_allocations();
        for key in (0..size).step_by(3) {
            map.insert(key, key * 2);
            map.remove(&key);
        }
        assert_eq!(persistent_node_allocations(), start);
    }
}
