use super::*;

/// Resolve a chain from its outer end beside as many independent loans.
/// Every call edge is followed once, even with the definitions in this
/// order. A subsequent lookup costs the same at every depth.
#[test]
fn forwarding_uses_resolved_origins_at_each_call() {
    for n in [8, 64, 512] {
        let mut export = return_call_fixture("x");
        let operation = library();
        let expected = standard_library::on_expiry(&operation).unwrap();
        let mut target = operation.name.clone();
        export.functions.clear();
        for i in 0..n {
            let name = format!("loan{i}");
            export.functions.push(wrapper(&name, &target));
            export
                .functions
                .push(wrapper(&format!("other{i}"), &operation.name));
            target = name;
        }
        export.functions.reverse();
        export.functions.push(operation);
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionIndex::new(&export).unwrap()
        });
        assert_eq!(index.returns.len(), 2 * n + 1);
        assert_eq!(index.returns[&target].expiry, expected);
        assert!(work >= 2 * n && work <= 32 * n, "n={n}, work={work}");
        let mut index = index;
        let (_, lookup) = crate::instrumentation::measure_deterministic_work(|| {
            index.resolve(&export.functions[1]).unwrap();
        });
        assert_eq!(lookup, 1);
    }
}

#[test]
fn borrowed_payloads_flow_outward_without_confusing_boxes_and_references() {
    use crate::languages::rust::schema::{Enum, Variant};
    for count in [16, 64, 256] {
        let mut export = crate::languages::rust::test_support::return_call_fixture("x");
        let mut field = Type::Reference {
            mutable: true,
            pointee: Box::new(Type::U32),
        };
        for i in 0..count {
            for (name, payload) in [
                (format!("borrow{i}"), field.clone()),
                (
                    format!("owner{i}"),
                    Type::Box {
                        pointee: Box::new(Type::U32),
                    },
                ),
            ] {
                export.enums.push(Enum {
                    name,
                    generic: None,
                    arguments: vec![],
                    variants: vec![Variant {
                        name: "Full".into(),
                        fields: vec![payload],
                        field_names: vec![],
                    }],
                });
            }
            field = Type::Enum {
                name: format!("borrow{i}"),
            };
        }
        export.enums.reverse();
        let (names, work) =
            crate::instrumentation::measure_deterministic_work(|| carriers(&export));
        assert_eq!(names.len(), count);
        assert!(names.iter().all(|name| name.starts_with("borrow")));
        assert_eq!(work, 3 * count);
    }
}
