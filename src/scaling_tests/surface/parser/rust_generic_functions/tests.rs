use super::*;

#[test]
fn each_declared_loan_binds_only_its_own_parameters() {
    use std::fmt::Write;
    for n in [8, 64, 512] {
        let mut source = String::from("verifying \"src.rs\";\n");
        for i in 0..n {
            writeln!(
                source,
                "fn helper{i}<T>(xs: &mut Vec<T>, i: usize) -> &mut T {{
                owns *xs;
                consumes Vec<T>(*xs);
                produces element_loan<Vec<T>, T>(xs, old(xs.len()) / 2usize + i, result, old(*xs));
                produces *result;
                produces T(*result);
            }}"
            )
            .unwrap();
            writeln!(
                source,
                "fn unrelated{i}(x: u32) -> u32 {{ ensures result == x; }}"
            )
            .unwrap();
        }
        let project = ClickProject::new(
            "entry.click",
            [ClickModuleSource::new("entry.click", source, [])],
        );
        let (declarations, work) = crate::instrumentation::measure_deterministic_work(|| {
            project.rust_loan_declarations().unwrap()
        });
        assert_eq!(declarations.len(), n);
        assert!((n..=150 * n).contains(&work), "n={n}, work={work}");
    }
}

#[test]
fn loan_contracts_are_indexed_once_and_instantiated_for_the_matching_heads() {
    use crate::languages::rust::{
        LoanBacking, LoanExpiry, LoanInput, LoanResult, ReturnedLoan, names,
    };
    use std::fmt::Write;
    let mut operation = names::path_name(&["Vec", "index"]);
    names::push_type_argument(&mut operation, "T");
    for n in [8, 64, 512] {
        let mut loans = BTreeMap::new();
        let mut input = String::new();
        for i in 0..n {
            let function = format!("f{i}");
            loans.insert(
                function.clone(),
                LoanResult::Whole(ReturnedLoan {
                    projection: Default::default(),
                    operation: operation.clone(),
                    receiver: 0,
                    arguments: vec![if i % 2 == 0 {
                        LoanInput::Usize(i as u64)
                    } else {
                        LoanInput::Observed {
                            receiver: 0,
                            observer: LoanObserver::named("Vec::len").unwrap(),
                        }
                    }],
                    backing: LoanBacking::Shared,
                    expiry: LoanExpiry {
                        name: "release".into(),
                        with_result: true,
                        arguments: 1,
                    },
                    transparent: true,
                }),
            );
            // The parameter shares the library's private view label.
            writeln!(input, "fn {function}<T>(backing: &Vec<T>) -> &T {{}}").unwrap();
            writeln!(
                input,
                "fn other{i}<T>(v: T) -> T {{ ensures result == v; }}"
            )
            .unwrap();
        }
        input.push_str("fn Vec::index<T>(v: &Vec<T>, i: usize) -> &T { views *v; views Vec<T>(*v) as backing; projects loan<T>(result, i) from backing; }");
        input.push_str("fn Vec::len<T>(data: &Vec<T>) -> usize { views *data; ensures result == model::size(old(*data)); }");
        let (tokens, positions) = tokenizer::tokenize(&input, None).unwrap();
        let len = tokens.len();
        let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
            write_returned_loans(tokens, positions, &loans, &Default::default())
                .unwrap()
                .0
        });
        assert_eq!(
            written
                .iter()
                .filter(|t| matches!(t, Token::RustLoanSource(name) if name == "backing"))
                .count(),
            2 * n
        );
        let indices = written.iter().filter_map(|token| match token {
            Token::UInt64Number(i) => Some(*i),
            _ => None,
        });
        assert!(indices.eq((0..n as u64).step_by(2)));
        let observed = written.iter().filter_map(|token| match token {
            Token::RustLoanInput(input) => Some(input),
            _ => None,
        });
        assert_eq!(observed.clone().count(), n / 2);
        for binding in observed {
            assert_eq!(binding.parameters.as_ref(), &["backing"]);
            assert_eq!(
                binding.projections[&LoanObserver::named("Vec::len").unwrap()],
                "model::size"
            );
        }
        assert!(
            work >= len && work <= 4 * (len + written.len()),
            "n={n}, work={work}"
        );
    }
}

#[test]
fn writing_an_instance_does_not_revisit_the_generic_proof_or_measure() {
    let mut baseline = None;
    for count in [16, 64, 256] {
        let proof = "step();".repeat(count);
        let measure = "0, ".repeat(count);
        let input = format!(
            "fn m::identity<T>(x: T) -> T {{ decreases ({measure}0); ensures result == x by {{ {proof} }} }}"
        );
        let (tokens, positions) = tokenizer::tokenize(&input, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let (parsed, preparation) =
            crate::instrumentation::measure_deterministic_work(|| block_at(&source, 0));
        let (_, block) = parsed.unwrap().unwrap();
        assert!(
            preparation >= count && preparation <= 2 * source.len(),
            "{preparation}"
        );
        let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
            instance(&source, 0, &block, &["u32".into()], Some(&["x".into()]))
        });
        assert!(work > 0);
        let sample = (written.unwrap().len(), work);
        assert_eq!(sample, *baseline.get_or_insert(sample));
    }
}

#[test]
fn collection_cleanup_indexes_the_impl_heads_and_only_copies_the_guard() {
    use crate::languages::rust::names::{indexed_path, path_name, push_type_argument};
    let cleanup = path_name(&["guard", "Cleanup"]);
    for n in [16, 64, 256] {
        // A library instance can precede its implementation. Its copied
        // contract must not visit the growing method proof per caller.
        // Each outer collection selects the inner rule by its owner type
        // among n unrelated rules, independent of the declaration order.
        let input = format!(
            "fn Vec::drop<T>(v: Vec<T>) {{
                consumes Vec<T>(v); requires forall (i: usize) {{ i < vec::len(v) implies Destruct::ready<T>(vec::get(v, i)) }};
            }}
            impl<T> Destruct for guard::Cleanup<T> {{
                fn drop_glue(self) {{
                    requires self != guard::Cleanup<T>::Pending;
                }} by {{ {} }}
            }}",
            "step();".repeat(n)
        );
        let mut instances = Instances::new();
        let mut implementations = ImplInstances::new();
        let mut elements = Vec::new();
        for i in 0..n {
            let parameter = format!("U{i}");
            let mut element = cleanup.clone();
            push_type_argument(&mut element, &parameter);
            instances.insert(
                vec![indexed_path(&["Vec"]).unwrap().instance(&element)],
                Some(vec!["v".into()]),
            );
            instances.insert(vec![element.clone()], Some(vec!["v".into()]));
            elements.push(element);
            implementations.insert(vec![parameter], BTreeMap::new());
        }
        let functions = BTreeMap::from([(path_name(&["Vec", "drop"]), instances)]);
        let methods = BTreeMap::from([(
            ImplKey::Destructor(RustDestructor::Glue(cleanup.clone())),
            implementations,
        )]);
        let (tokens, positions) = tokenizer::tokenize(&input, None).unwrap();
        let (tokens, positions) = rust_drop_contracts::qualify_calls(tokens, positions);
        let size = tokens.len();
        let mut callbacks = InterfaceCallbacks::new();
        let types = rust_drop_contracts::DropTypes::default();
        let mut parameters = rust_type_resources::TypeParameters::default();
        let (expanded, work) = crate::instrumentation::measure_deterministic_work(|| {
            expand_generic_functions(
                tokens,
                positions,
                &functions,
                &methods,
                &mut parameters,
                types,
                &mut callbacks,
            )
        });
        assert_eq!(callbacks.len(), 2 * n);
        for element in elements {
            let mut caller = path_name(&["Vec", "drop"]);
            let mut outer = caller.clone();
            push_type_argument(&mut caller, &element);
            push_type_argument(
                &mut outer,
                &indexed_path(&["Vec"]).unwrap().instance(&element),
            );
            let callee = RustDestructor::Glue(element).contract_name();
            assert_eq!(callbacks[&caller], BTreeSet::from([callee]));
            assert_eq!(callbacks[&outer], BTreeSet::from([caller]));
        }
        let (tokens, positions, written, selections) = expanded.unwrap();
        assert_eq!(parameters.declared.len(), n);
        assert_eq!(positions.len(), tokens.len());
        let count = |name: &str| {
            tokens
                .iter()
                .filter(|t| matches!(t, Token::Ident(word) if word == name))
                .count()
        };
        assert_eq!(count("drops"), 0);
        // A method is parsed just once, even when two callers need
        // its conditions. The callers now carry only nominal selections.
        assert_eq!(count("Pending"), n + 1);
        assert_eq!(count("forall"), 2 * n);
        assert_eq!(selections.nodes.len(), 2 * n);
        assert_eq!(count("step"), n);
        assert_eq!(written.len(), 3 * n);
        assert!(
            written
                .iter()
                .all(|&at| matches!(&tokens[at], Token::Ident(s) if s == "impl" || s == "fn"))
        );
        assert!(
            work >= 16 * n && work <= 4 * (size + tokens.len()),
            "n={n}, work={work}"
        );
    }
}

#[test]
fn nested_element_cleanup_visits_shared_unguarded_payloads_once() {
    use crate::languages::rust::{
        EnumInstance, names,
        schema::{Enum, Type, Variant},
    };

    for n in [16, 64, 256] {
        for (guarded, nested_vectors) in [(false, false), (true, false), (false, true)] {
            // Two fields may share a payload. Interleave collections
            // to check reuse across separate library instances.
            let mut enums = BTreeMap::new();
            let mut instances = Instances::new();
            let mut element = String::from("Flag");
            for i in 0..n {
                let mut child = Type::Enum { name: element };
                if nested_vectors {
                    instances.insert(
                        vec![child.resource_type_name().unwrap()],
                        Some(vec!["v".into()]),
                    );
                    child = Type::Collection {
                        constructor: "Vec".into(),
                        element: Box::new(child),
                    };
                }
                element = format!("Layer{i}");
                enums.insert(
                    element.clone(),
                    EnumInstance {
                        value_type: crate::kernel::TypeParameterName::intern(&element),
                        declaration: Enum {
                            name: element.clone(),
                            has_drop: false,
                            generic: None,
                            arguments: vec![],
                            variants: vec![Variant {
                                name: "Hold".into(),
                                field_names: vec![],
                                fields: vec![child; if guarded { 1 } else { 2 }],
                            }],
                        },
                    },
                );
            }
            let clause = if guarded {
                "requires self != Flag::Pending;"
            } else {
                "ensures true;"
            };
            let input = format!(
                "fn Vec::drop<T>(v: Vec<T>) {{
                    consumes Vec<T>(v); requires forall (i: usize) {{ i < vec::len(v) implies Destruct::ready<T>(vec::get(v, i)) }};
                 }}
                 impl Destruct for Flag {{ fn drop_glue(self) {{ {clause} }} }}"
            );
            let (tokens, positions) = tokenizer::tokenize(&input, None).unwrap();
            let (tokens, positions) = rust_drop_contracts::qualify_calls(tokens, positions);
            let mut caller = names::path_name(&["Vec", "drop"]);
            instances.insert(vec![element.clone()], Some(vec!["v".into()]));
            let functions = BTreeMap::from([(caller.clone(), instances)]);
            names::push_type_argument(&mut caller, &element);
            let mut callbacks = InterfaceCallbacks::new();
            let types = rust_drop_contracts::DropTypes {
                enums: &enums,
                ..Default::default()
            };
            let (expanded, work) = crate::instrumentation::measure_deterministic_work(|| {
                expand_generic_functions(
                    tokens,
                    positions,
                    &functions,
                    &BTreeMap::new(),
                    &mut Default::default(),
                    types,
                    &mut callbacks,
                )
            });
            let (tokens, _, _, selections) = expanded.unwrap();
            let matches = tokens
                .iter()
                .filter(|t| matches!(t, Token::Ident(word) if word == "match"))
                .count();
            assert_eq!(matches, 0);
            // A shared payload is one node, even before we know whether
            // a consuming method has value conditions.
            assert!(selections.nodes.len() <= 2 * n + 2);
            assert_eq!(
                selections
                    .nodes
                    .values()
                    .filter(|op| matches!(op, program_predicates::Selection::Cases { .. }))
                    .count(),
                n
            );
            let callee = if nested_vectors {
                assert_eq!(callbacks.len(), n + 1);
                let mut inner = names::path_name(&["Vec", "drop"]);
                names::push_type_argument(&mut inner, &format!("Layer{}", n - 2));
                inner
            } else {
                RustDestructor::Glue("Flag".into()).contract_name()
            };
            assert_eq!(callbacks[&caller], BTreeSet::from([callee]));
            // Account for both the shared type graph and the emitted
            // methods. A nested owner has one declaration per layer.
            let upper = 12 * n + 4 * tokens.len();
            assert!(
                (n..=upper).contains(&work),
                "n={n}, guarded={guarded}, nested={nested_vectors}, tokens={}, work={work}",
                tokens.len(),
            );
        }
    }
}

#[test]
fn returned_projections_share_one_view_index_across_many_fields() {
    use crate::languages::rust::{LoanResult, LoanTarget};
    use std::fmt::Write;
    for n in [8, 64, 512] {
        let mut source = String::from("verifying \"src.rs\";\nfn many<T>(xs: &Vec<T>) -> (");
        source.push_str(&"&T,".repeat(n));
        source.push_str(") { views *xs; views Vec<T>(*xs) as source;\n");
        for i in 0..n {
            writeln!(
                source,
                "projects element_view<Vec<T>, T>(result.{i}, old(*xs)) from source;"
            )
            .unwrap();
        }
        source.push('}');
        let project = ClickProject::new(
            "entry.click",
            [ClickModuleSource::new("entry.click", source, [])],
        );
        let (loans, work) = crate::instrumentation::measure_deterministic_work(|| {
            project.rust_loan_declarations().unwrap()
        });
        let Some(LoanResult::Fields(fields)) = &loans["many"] else {
            panic!("expected fields")
        };
        assert_eq!(fields.len(), n);
        for (i, field) in fields.iter().enumerate() {
            assert_eq!(field.target, LoanTarget::Field(i));
            assert_eq!(field.call.inputs, [LoanInput::Parameter(0)]);
        }
        assert!((n..=70 * n).contains(&work), "n={n}, work={work}");
    }
}
