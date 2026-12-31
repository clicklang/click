use super::*;

// The nested arm opens exactly one child. The other alternative takes a
// different field. No prefix is duplicated for the descendant leaves.
#[test]
fn nested_projections_follow_each_written_pattern_once() {
    let samples = [8, 32, 128].map(|depth| {
        let mut nested = None;
        for _ in 0..depth {
            let item = SurfaceBinder::fresh();
            let child = SurfaceBinder::fresh();
            let body = match nested {
                Some(arms) => SyntaxTerm::AlgebraicMatch {
                    scrutinee: Box::new(child.reference()),
                    arms,
                },
                None => child.reference(),
            };
            nested = Some(vec![
                AlgebraicMatchArm {
                    type_name: "Choice".into(),
                    variant: "Now".into(),
                    body: item.reference(),
                    bindings: vec![SurfaceBinder::fresh(), item],
                },
                AlgebraicMatchArm {
                    type_name: "Choice".into(),
                    variant: "Later".into(),
                    body,
                    bindings: vec![child],
                },
            ]);
        }
        let (projection, work) = crate::instrumentation::measure_deterministic_work(|| {
            Projection::of(nested.as_ref().unwrap()).unwrap()
        });
        let Projection::Match(projection) = projection else {
            panic!("expected a match")
        };
        assert_eq!(projection.path.len(), depth);
        for (i, branch) in projection.path.iter().enumerate() {
            assert_eq!(branch.cases[0], ProjectionCase::Pass(1));
            assert_eq!(
                branch.cases[1],
                if i + 1 == depth {
                    ProjectionCase::Pass(0)
                } else {
                    ProjectionCase::Nested {
                        field: 0,
                        node: i + 1,
                    }
                }
            );
        }
        work
    });
    for [prev, next] in samples.array_windows() {
        assert!(*prev > 0 && *next <= 4 * prev, "{samples:?}");
    }
}
