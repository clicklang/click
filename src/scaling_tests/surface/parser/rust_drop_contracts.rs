use super::*;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn readiness_uses_the_arguments_written_in_the_contract() {
    use std::fmt::Write;
    for n in [16, 64, 256] {
        for count in [1, n] {
            let mut text = "impl Destruct for State {
                fn drop_glue(self) { requires (self != State::Pending); }
            }"
            .to_string();
            let head = tokenizer::tokenize(&text, None).unwrap().0.len();
            text.push_str("extern fn release(");
            for i in 0..n {
                write!(text, "arg{i}: State,").unwrap();
            }
            text.push_str(") {");
            for i in n - count..n {
                write!(text, "requires Destruct::ready<State>(arg{i});").unwrap();
            }
            text.push('}');
            let (tokens, positions) = tokenizer::tokenize(&text, None).unwrap();
            let (tokens, positions) = rust_drop_contracts::qualify_calls(tokens, positions);
            let len = tokens.len();
            let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
            let mut callbacks = InterfaceCallbacks::new();
            let mut drops = DropContracts::default();
            drops.implementations.push(0);
            // Resolve the shared library signature before measuring
            // the selected contract, just as the parser does.
            let types = DropTypes::default();
            let (output, work) = measure_deterministic_work(|| {
                drops
                    .instance("release".into(), "release", &[], &[], head..len)
                    .unwrap();
                drops
                    .specialize(
                        source,
                        BTreeSet::new(),
                        &TypeParameters::default(),
                        types,
                        &mut callbacks,
                    )
                    .unwrap()
                    .0
            });
            let names = output.iter().filter_map(|(token, _)| match token {
                Token::Ident(name) if name.starts_with("arg") => Some(name.clone()),
                _ => None,
            });
            assert!(names.eq((0..n).chain(n - count..n).map(|i| format!("arg{i}"))));
            assert_eq!(callbacks.len(), 1);
            assert_eq!(callbacks["release"].len(), 1);
            assert!(
                (count..=4 * (len + output.len())).contains(&work),
                "n={n}, count={count}, work={work}"
            );
        }
    }
}

#[test]
fn project_only_the_nontrivial_guards_of_a_shared_destructor() {
    use super::super::program_predicates::{Selection, Variant};
    let mut samples = Vec::new();
    for n in [16, 64, 256] {
        let source = format!(
            "extern void cleanup(int32 item) {{
                {} requires item != 1;
                requires item == 2; ensures true;
            }} extern void clear(int32 item) {{ ensures true; }}",
            "requires true; ".repeat(n),
        );
        let mut parser = Parser::new(&source).unwrap();
        let file = parser.parse_file_items(&[]).unwrap();
        let mut selections = Selections::default();
        for operation in ["cleanup", "clear"] {
            selections.nodes.insert(
                operation.into(),
                Selection::Contract {
                    operation: operation.into(),
                    receiver: "item".into(),
                    resource: "State".into(),
                },
            );
        }
        // No expansion of a shared, unconditional child, even though
        // there are two paths to it at every level.
        let mut child = String::from("clear");
        for i in 0..n {
            let ty = format!("Level{i}");
            selections.nodes.insert(
                ty.clone(),
                Selection::Cases {
                    datatype: ty.clone(),
                    variants: vec![Variant {
                        name: "Pair".into(),
                        fields: vec![Some(child.clone()), Some(child)],
                    }],
                },
            );
            child = ty;
        }
        let (table, cold) = measure_deterministic_work(|| {
            selections.bind(&parser, file.function_blocks()).unwrap()
        });
        assert!(table[&child].body.is_none());
        let project = |i| {
            let receiver = SyntaxTerm::Binding(format!("value{i}"));
            let Some(SyntaxProposition::And(left, right)) = table["cleanup"].at(&receiver).unwrap()
            else {
                panic!("two guards")
            };
            for term in [left, right] {
                assert!(matches!(*term,SyntaxProposition::Comparison{left,..} if left==receiver));
            }
        };
        let (_, unit) = measure_deterministic_work(|| project(0));
        let (_, warm) = measure_deterministic_work(|| {
            for i in 1..=n {
                project(i);
            }
        });
        assert!(
            unit > 0 && warm == n * unit,
            "n={n}, warm={warm}, unit={unit}"
        );
        samples.push((cold, unit));
    }
    assert!(
        samples[0].0 > 0
            && samples
                .windows(2)
                .all(|p| p[1].0 <= 5 * p[0].0 && p[0].1 == p[1].1),
        "{samples:?}"
    );
}

/// A record guard is compiled once. Selecting the same fields in a
/// product must bind by declaration name, even with a different layout.
#[test]
fn product_guards_bind_each_field_once_in_constructor_order() {
    use super::super::program_predicates::Selection;
    use crate::languages::interface::InterfaceType;

    let costs = [16_u32, 64, 256].map(|n| {
        let fields = (0..n)
            .map(|i| (format!("f{i}"), InterfaceType::Int32, 4 * i, 4))
            .collect();
        let layout = RecordLayout::from_explicit_fields(fields, 4 * n, 4).unwrap();
        let mut parser = Parser::new(
            "extern void cleanup(struct packet* item) { requires item->f0 == 1; ensures true; }",
        )
        .unwrap();
        parser.struct_layouts.insert("packet".into(), layout);
        let file = parser.parse_file_items(&[]).unwrap();
        let mut selections = Selections::default();
        selections.receiver_inputs.insert("cleanup".into(), 0);
        selections.nodes.insert(
            "record".into(),
            Selection::Contract {
                operation: "cleanup".into(),
                receiver: "item".into(),
                resource: "packet".into(),
            },
        );
        selections.nodes.insert(
            "product".into(),
            Selection::Product {
                contract: "record".into(),
                datatype: "packet".into(),
                variant: "New".into(),
                fields: (0..n).rev().map(|i| format!("f{i}")).collect(),
            },
        );
        let (table, work) = measure_deterministic_work(|| {
            selections.bind(&parser, file.function_blocks()).unwrap()
        });
        let Some(SyntaxProposition::Comparison {
            left: SyntaxTerm::AlgebraicMatch { arms, .. },
            ..
        }) = &table["product"].body
        else {
            panic!("expected a guard on the constructor");
        };
        let [arm] = arms.as_slice() else {
            panic!("expected one constructor")
        };
        assert_eq!(arm.bindings.len(), n as usize);
        let SyntaxTerm::If { condition, .. } = &arm.body else {
            panic!("expected the field comparison");
        };
        assert!(
            matches!(condition.as_ref(), SyntaxProposition::Comparison { left, .. }
            if left == &arm.bindings.last().unwrap().reference())
        );
        assert!(work >= n as usize);
        work
    });
    assert!(costs.windows(2).all(|p| p[1] <= 5 * p[0]), "{costs:?}");
}
