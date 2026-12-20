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

#[test]
fn constructor_selection_and_exhaustiveness_use_the_declaration_index() {
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let variants: Vec<_> = (0..count)
            .map(|i| AlgebraicVariantType {
                name: format!("V{:03}", (i * 7) % count),
                fields: vec![AlgebraicValueType::Integer],
            })
            .collect();
        let mut names: Vec<_> = variants.iter().rev().map(|v| v.name.clone()).collect();
        let ty = AlgebraicType::single("Choice".into(), vec![], variants.into()).unwrap();
        let (selected, fixed) = measure_deterministic_work(|| ty.variant("V000"));
        assert_eq!(selected.unwrap().name, "V000");
        assert!(ty.variant("missing").is_none());
        let (arms, all) =
            measure_deterministic_work(|| ty.match_variants(&names, String::as_str, |_, _| true));
        let arms = arms.unwrap();
        assert_eq!(arms.len(), count);
        assert!(
            arms.iter()
                .zip(&names)
                .all(|((_, def), name)| &def.name == name)
        );
        assert!(
            ty.match_variants(&names[..count - 1], String::as_str, |_, _| true)
                .is_none()
        );
        names[1] = names[0].clone();
        assert!(
            ty.match_variants(&names, String::as_str, |_, _| true)
                .is_none()
        );
        assert!(fixed > 0 && all >= count);
        samples.push((fixed, all));
    }
    for pair in samples.windows(2) {
        let [a, b] = pair else { unreachable!() };
        assert!(b.0 <= a.0 + 2 && b.1 <= 6 * a.1, "{samples:?}");
    }
}
