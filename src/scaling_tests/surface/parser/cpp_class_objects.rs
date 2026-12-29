use super::*;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn template_members_bind_once_and_only_visit_matching_records() {
    let (tokens, positions) =
        tokenizer::tokenize("this->T + obj.T + ns::T + sizeof(T)", None).unwrap();
    let body = tokens.into_iter().zip(positions).collect::<Vec<_>>();
    let at = body[0].1.clone();
    for n in [16, 64, 256] {
        let mut written = BTreeMap::new();
        let mut records = BTreeMap::new();
        for i in 0..n {
            written.insert(
                format!("C{i}<T>"),
                WrittenClass {
                    base: Some("Holder<T>".into()),
                    declared: vec![],
                    defined: BTreeMap::from([("get".into(), body.clone())]),
                    position: at.clone(),
                    parameters: Some(vec!["T".into()]),
                    held: vec![],
                },
            );
            records.insert(format!("C{i}<unsigned long>"), String::new());
            records.insert(format!("Other{i}<unsigned long>"), String::new());
        }
        let (instances, work) = measure_deterministic_work(|| class_instances(&written, &records));
        let instances = instances.unwrap();
        assert_eq!(instances.len(), n);
        for (_, instance) in instances {
            assert_eq!(instance.base.as_deref(), Some("Holder<unsigned long>"));
            let actual = &instance.defined["get"];
            assert_eq!(actual.iter().filter(|t| is_ident(Some(t), "T")).count(), 3);
            assert!(actual.windows(2).any(|pair| is_ident(pair.first(), "unsigned")
                && is_ident(pair.last(), "long")));
        }
        assert!((4 * n..=32 * n).contains(&work), "n={n}, work={work}");
    }
}
