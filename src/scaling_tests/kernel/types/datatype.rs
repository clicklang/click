use super::*;
use crate::instrumentation::measure_deterministic_work;

/// A constructor depends twice on the next declaration in reverse
/// grounding order. Additional independent declarations must have no
/// effect on the work to compare or select a finished type.
#[test]
fn resolution_and_grounding_follow_the_declaration_graph() {
    let mut samples = vec![];
    for size in [16, 64, 256] {
        let key = |i| AlgebraicValueType::application(format!("Node{i:04}"), vec![]);
        let mut entries = BTreeMap::new();
        for i in 0..size {
            let fields = if i + 1 == size {
                vec![]
            } else {
                vec![key(i + 1), key(i + 1)]
            };
            entries.insert(
                key(i),
                Arc::from([AlgebraicVariantType {
                    name: "Node".into(),
                    fields,
                }]),
            );
        }
        let root = key(0);
        let more = entries.clone();
        let (first, work) = measure_deterministic_work(|| AlgebraicSchemas::new(entries));
        let mut more = more;
        for i in size..size * 2 {
            more.insert(
                key(i),
                Arc::from([AlgebraicVariantType {
                    name: "Extra".into(),
                    fields: vec![],
                }]),
            );
        }
        let second = AlgebraicSchemas::new(more);
        let (_, read) = measure_deterministic_work(|| {
            let a = first.resolve(&root).unwrap();
            let b = second.resolve(&root).unwrap();
            assert!(a == b);
            assert!(a.schemas == b.schemas);
        });
        assert!(work >= size && read > 0);
        samples.push((work, read));
    }
    assert!(
        samples
            .windows(2)
            .all(|pair| pair[1].0 <= 5 * pair[0].0 && pair[1].1 == pair[0].1),
        "{samples:?}"
    );
}
