use super::*;
use crate::instrumentation::measure_deterministic_work;
use std::hash::{Hash, Hasher};

/// A tree walk here would visit 2^depth leaves. Construction, hashing,
/// equality and projections should all read immediate children only.
#[test]
fn application_work_follows_distinct_nodes() {
    let mut measurements = Vec::new();
    for depth in [16, 64, 256] {
        let unrelated: Vec<_> = (0..depth)
            .map(|n| TypeApplication::new(format!("Unrelated{n}"), vec![]))
            .collect();
        let build = || {
            let mut child = AlgebraicValueType::Integer;
            for _ in 0..depth {
                child = AlgebraicValueType::application("Pair".into(), vec![child.clone(), child]);
            }
            child
        };
        let (root, cold) = measure_deterministic_work(build);
        let (copy, warm) = measure_deterministic_work(build);
        assert_eq!(cold, warm);
        let (_, read) = measure_deterministic_work(|| {
            assert!(root == copy);
            let AlgebraicValueType::Application(app) = &root else {
                unreachable!()
            };
            assert_eq!(app.name(), "Pair");
            assert!(app.arguments()[0] == app.arguments()[1]);
            let mut hash = crate::id_hash::FingerprintHasher::default();
            root.hash(&mut hash);
            std::hint::black_box(hash.finish());
            let again = TypeApplication::new("Pair".into(), app.arguments().to_vec());
            assert!(&again == app);
        });
        assert!(cold >= depth);
        assert!(read > 0);
        measurements.push((cold / depth, read));
        drop(unrelated);
    }
    assert!(
        measurements.windows(2).all(|pair| pair[0] == pair[1]),
        "{measurements:?}"
    );
}
