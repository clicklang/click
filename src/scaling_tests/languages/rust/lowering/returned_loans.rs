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

#[test]
fn conditional_origins_follow_each_arm_once() {
    let mut get = library();
    get.core_method = Some("Vec::get".into());
    get.name = names::path_name(&["Vec", "get"]);
    names::push_type_argument(&mut get.name, "u32");
    get.return_type = Type::Enum {
        name: names::option_type_name("&u32"),
    };
    for n in [8usize, 64, 512] {
        let mut f = wrapper("pick", &get.name);
        f.return_type = get.return_type.clone();
        f.parameters.push(Place {
            name: "flag".into(),
            value_type: Type::Bool,
            span: Span { line: 1, column: 1 },
        });
        let mir = f.mir.as_mut().unwrap();
        let mut second = mir.blocks[0].clone();
        let T::Call { arguments, .. } = &mut second.terminator else {
            unreachable!()
        };
        arguments[1] = E::UsizeInteger { value: 0 };
        mir.blocks.push(second);
        let first = mir.blocks[0].clone();
        for i in 0..n {
            mir.blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Goto { target: i + 4 },
            });
        }
        mir.blocks[0].terminator = T::If {
            condition: E::Local {
                name: "flag".into(),
            },
            then_target: 3,
            else_target: 2,
        };
        mir.blocks.push(first);
        let mut export = return_call_fixture("x");
        export.functions = vec![f, get.clone()];
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionIndex::new(&export).unwrap()
        });
        let selected = &index.returns["pick"];
        let (guard, other) = selected.alternative.as_ref().unwrap();
        assert_eq!(*guard, 2);
        assert_eq!(selected.interface.inputs[1], LoanInput::Parameter(1));
        assert_eq!(other.interface.inputs[1], LoanInput::Usize(0));
        assert!(work >= n && work <= 16 * n, "n={n}, work={work}");
    }
}
