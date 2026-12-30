use super::*;
use crate::instrumentation::measure_deterministic_work;

fn input(local: usize) -> Value {
    Value {
        local: Some(local),
        slots: BTreeSet::from([0]),
    }
}

#[test]
fn generic_drop_follows_each_call_edge_once_and_reuses_the_summary() {
    let id = a::FunDeclId::from_usize;
    for n in [16, 64, 256] {
        let mut index = Index::default();
        // A diamond at each level. All calls return the first parameter
        // and may drop the second. No traversal of the unrelated bodies.
        index.bodies.insert(
            id(0),
            Body {
                parameters: 2,
                moves: BTreeMap::from([(0, Some(1))]),
                drops: vec![input(2)],
                ..Body::default()
            },
        );
        for i in 1..=n {
            let edge = |result| Call {
                callee: id(i - 1),
                types: vec![BTreeSet::from([0])],
                arguments: vec![input(1), input(2)],
                result,
            };
            index.bodies.insert(
                id(i),
                Body {
                    parameters: 2,
                    calls: vec![edge(Some(0)), edge(None)],
                    ..Body::default()
                },
            );
            index.bodies.insert(id(n + i), Body::default());
        }
        let (_, cold) = measure_deterministic_work(|| {
            let summary = index.summary(id(n)).unwrap();
            assert_eq!(summary.returned, Some(0));
            assert_eq!(summary.dropped, BTreeMap::from([(1, BTreeSet::from([0]))]));
            assert!(summary.opaque.is_empty());
        });
        assert!((n..=20 * n).contains(&cold), "n={n}, work={cold}");
        assert_eq!(index.bodies.len(), n);
        let (_, warm) = measure_deterministic_work(|| {
            for i in 0..n {
                assert!(index.summary(id(i)).is_some());
                assert!(index.summary(id(3 * n + i)).is_none());
            }
        });
        assert_eq!(warm, 2 * n);
    }
}

#[test]
fn whole_value_origins_share_successful_and_invalidated_move_chains() {
    for n in [16, 64, 256] {
        for invalid in [false, true] {
            let mut body = Body {
                parameters: 1,
                ..Body::default()
            };
            for i in 1..=n {
                body.define(i + 1, Some(i));
            }
            if invalid {
                body.define(1, None);
            }
            let (_, work) = measure_deterministic_work(|| {
                for i in (2..=n + 1).rev() {
                    assert_eq!(body.origin(i), (!invalid).then_some(0));
                }
            });
            assert!((n..=2 * n).contains(&work), "n={n}, work={work}");
        }
    }
}
