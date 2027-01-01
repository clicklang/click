use super::*;
use crate::languages::interface::InterfaceType;
use crate::languages::rust::{
    EnumInstance, names,
    schema::{Enum, Type, Variant},
};

/// The work of writing out the type resources of a sidecar with `impls`
/// inherent `impl` blocks of `methods` methods each, every one owning a
/// struct's option-of-box field.
fn type_resource_work(impls: usize, methods: usize) -> (usize, usize) {
    let mut layouts = BTreeMap::new();
    let cell = crate::languages::rust::names::path_name(&["boxed", "Cell"]);
    layouts.insert(
        cell.clone(),
        RecordLayout::from_explicit_fields(
            vec![("value".into(), InterfaceType::Int32, 0, 4)],
            4,
            4,
        )
        .unwrap(),
    );
    let payload = Type::Box {
        pointee: Box::new(Type::Record { name: cell.clone() }),
    };
    let option = names::option_type_name(&payload.resource_type_name().unwrap());
    let value_type = crate::kernel::TypeParameterName::intern("option");
    let enums = BTreeMap::from([(
        option.clone(),
        EnumInstance {
            value_type,
            declaration: Enum {
                has_drop: false,
                name: option.clone(),
                generic: Some("Option".into()),
                arguments: vec![payload.clone()],
                variants: vec![
                    Variant {
                        name: "None".into(),
                        field_names: vec![],
                        fields: vec![],
                    },
                    Variant {
                        name: "Some".into(),
                        field_names: vec![],
                        fields: vec![payload],
                    },
                ],
            },
        },
    )]);
    let mut source = String::new();
    for holder in 0..impls {
        let name = crate::languages::rust::names::path_name(&["boxed", &format!("Holder{holder}")]);
        layouts.insert(
            name,
            RecordLayout::from_explicit_fields(
                vec![("slot".into(), InterfaceType::Parameter(value_type), 0, 8)],
                8,
                8,
            )
            .unwrap()
            .with_test_rust_field_type("slot", option.clone()),
        );
        source.push_str(&format!("impl boxed::Holder{holder} {{\n"));
        for method in 0..methods {
            source.push_str(&format!(
                "    fn m{method}(&mut self) {{ owns self.slot; ensures self.slot == Option<Box<boxed::Cell>>::None; }}\n"
            ));
        }
        source.push_str("}\n");
    }
    let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
    let length = tokens.len();
    let ((tokens, _, _), work) = crate::instrumentation::measure_deterministic_work(|| {
        write_type_resources(
            tokens,
            positions,
            BTreeSet::new(),
            &layouts,
            &enums,
            &BTreeMap::new(),
            BTreeSet::new(),
            &BTreeSet::new(),
            &mut BTreeSet::new(),
        )
        .unwrap()
    });
    // Every method's field gains its type resource, once on each side.
    let derived = tokens
        .iter()
        .filter(|token| matches!(token, Token::Ident(name) if name.starts_with("Option_A")))
        .count();
    assert_eq!(derived, 2 * impls * methods + 1, "{length}");
    (length, work)
}

#[test]
fn type_resources_are_written_in_one_pass_over_the_sidecar() {
    // Doubling the methods of one block, or the blocks, doubles the work:
    // each block's braces are matched once, not once per method.
    for samples in [
        [1, 2, 4, 8].map(|scale| type_resource_work(1, 16 * scale)),
        [1, 2, 4, 8].map(|scale| type_resource_work(16 * scale, 1)),
    ] {
        for pair in samples.windows(2) {
            let ((short, short_work), (long, long_work)) = (pair[0], pair[1]);
            assert!(
                long_work * short <= short_work * long + 64 * long,
                "{samples:?}"
            );
            assert!(long_work <= 4 * long, "{samples:?}");
        }
    }
}

/// The work of writing out what `uses` functions dropping a struct with a
/// vector consume, beside `unrelated` other structs with a vector.
fn struct_vector_work(uses: usize, unrelated: usize) -> usize {
    let vector = names::indexed_path(&["Vec"]).unwrap().instance("u32");
    let value_type = crate::kernel::TypeParameterName::intern("vec");
    let layout = || {
        RecordLayout::from_explicit_fields(
            vec![("entries".into(), InterfaceType::Parameter(value_type), 0, 8)],
            8,
            8,
        )
        .unwrap()
        .with_test_rust_field_type("entries", vector.clone())
    };
    let mut layouts = BTreeMap::from([(names::path_name(&["logs", "Log"]), layout())]);
    for other in 0..unrelated {
        layouts.insert(
            names::path_name(&["logs", &format!("Other{other}")]),
            layout(),
        );
    }
    let mut source = String::from("impl Destruct for logs::Log { fn drop_glue(self) {} }\n");
    for index in 0..uses {
        source.push_str(&format!(
            "fn logs::f{index}(log: logs::Log) {{ consumes logs::Log(log); }}\n"
        ));
    }
    let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
    let ((tokens, _, _), work) = crate::instrumentation::measure_deterministic_work(|| {
        write_type_resources(
            tokens,
            positions,
            BTreeSet::new(),
            &layouts,
            &BTreeMap::new(),
            &BTreeMap::new(),
            BTreeSet::new(),
            &BTreeSet::new(),
            &mut BTreeSet::new(),
        )
        .unwrap()
    });
    // Each move names the field's vector in place of the struct, as
    // does the receiver of the one consuming operation.
    let entries = tokens
        .iter()
        .filter(|token| matches!(token, Token::Ident(name) if name == "entries"))
        .count();
    assert_eq!(entries, uses + 1);
    assert_eq!(
        tokens
            .iter()
            .filter(|token| **token == Token::RustReceiverEnd)
            .count(),
        1
    );
    work
}

#[test]
fn a_struct_that_owns_a_vector_costs_its_own_fields_at_each_use() {
    // Bind the bundled declarations once, before measuring any sidecar.
    // Otherwise only the first sample pays for loading the library.
    assert!(super::super::rust_reference_authority::declares_type_resource("Vec"));
    let uses = [16, 32, 64, 128].map(|uses| struct_vector_work(uses, 0));
    for pair in uses.windows(2) {
        assert!(0 < pair[0] && pair[1] <= 2 * pair[0] + 16, "{uses:?}");
    }
    let unrelated = [0, 64, 256, 1024].map(|unrelated| struct_vector_work(16, unrelated));
    assert!(
        unrelated.iter().all(|&work| work == uses[0]),
        "{unrelated:?}"
    );
}

/// Grow both the methods inheriting one impl's parameter and unrelated
/// functions spelling their own parameter the same way. A binding is local
/// to its declaration, including an attached proof.
#[test]
fn copy_scopes_visit_each_declaration_and_its_uses_once() {
    use std::fmt::Write;
    let key = "__rust_copy_1_T";
    let bounds = BTreeSet::from([key.to_owned()]);
    for count in [8, 64, 512] {
        let mut source = String::from("impl<T: Copy> cells::Cell<T> {");
        for i in 0..count {
            writeln!(
                source,
                "fn get{i}(&self) -> T {{ views self.T; }} by {{ unfold(cell<T>(self)); }}"
            )
            .unwrap();
        }
        source.push('}');
        for i in 0..count {
            writeln!(source, "fn discard{i}<T>(x: T) {{ consumes T(x); }}").unwrap();
            writeln!(
                source,
                "fn duplicate{i}<T: Clone + Copy>(x: T) -> T {{ ensures result == x; }}"
            )
            .unwrap();
        }
        let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
        let length = tokens.len();
        let ((tokens, rewritten), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                scope_copy_parameters(tokens, positions, &bounds)
            });
        let uses = |word: &str| {
            tokens
                .iter()
                .filter(|token| matches!(token,Token::Ident(name) if name == word))
                .count()
        };
        assert_eq!(uses(key), 2 + count * 5);
        assert_eq!(uses("T"), count * 4);
        assert_eq!(rewritten.len(), length);
        assert!(
            (length..=3 * length).contains(&work),
            "n={count}, work={work}"
        );
    }
}

/// All arms have owners. Building a Boolean match for each one would
/// re-emit every other arm for every payload.
#[test]
fn owning_variants_are_elaborated_once_per_arm() {
    use crate::kernel::{AlgebraicType, AlgebraicValueType, AlgebraicVariantType, ProgramType};
    use std::fmt::Write;
    let mut samples = Vec::new();
    for count in [8, 32, 128] {
        let ty = AlgebraicType::with_imports(
            "Choice".into(),
            vec![],
            (0..count)
                .map(|i| AlgebraicVariantType {
                    name: format!("Arm{i}"),
                    fields: vec![AlgebraicValueType::Program(ProgramType::UInt32)],
                })
                .collect::<Vec<_>>()
                .into(),
            [],
        )
        .unwrap();
        let mut source = String::from("resource slot(o: Choice) { match o {");
        for i in 0..count {
            writeln!(source, "Choice::Arm{i}(value) => {{ owns item(value); }},").unwrap();
        }
        source.push_str("} }");
        let mut parser = enum_resource_parser(&source, &ty);
        let (parsed, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.parse_resource_definition(false).unwrap()
        });
        let body = parsed.composite_body.as_ref().unwrap();
        assert!(body.payloads.is_some());
        assert_eq!(body.contains.len(), count);
        assert!(work >= count);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

/// Each owned field projects the same embedded product, independent of
/// the number and order of the other fields.
#[test]
fn embedded_product_resources_use_their_declared_field_indices() {
    use crate::kernel::{AlgebraicType, AlgebraicValueType, AlgebraicVariantType, ProgramType};
    use std::fmt::Write;
    let mut samples = Vec::new();
    for width in [8, 32, 128] {
        let record = AlgebraicType::with_imports(
            "Wrap".into(),
            vec![],
            vec![AlgebraicVariantType {
                name: "Wrap".into(),
                fields: vec![AlgebraicValueType::Program(ProgramType::UInt32); width],
            }]
            .into(),
            [],
        )
        .unwrap();
        let ty = AlgebraicType::with_imports(
            "Choice".into(),
            vec![],
            vec![AlgebraicVariantType {
                name: "Item".into(),
                fields: vec![record.value_type()],
            }]
            .into(),
            [record],
        )
        .unwrap();
        let mut source = String::from("resource slot(o: Choice) { match o { Choice::Item(r) => {");
        for i in (0..width).rev() {
            writeln!(source, "owns item(r.{i});").unwrap();
        }
        source.push_str("}, } }");
        let mut parser = enum_resource_parser(&source, &ty);
        let (parsed, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.parse_resource_definition(false).unwrap()
        });
        let body = parsed.composite_body.as_ref().unwrap();
        assert_eq!(body.contains.len(), width);
        for (i, clause) in body.contains.iter().rev().enumerate() {
            assert!(matches!(clause, ResourceClause::Declared { arguments, .. }
                if matches!(arguments.as_slice(),
                    [SyntaxTerm::ProgramExpression(ProgramExpression::EnumField { index, .. })] if *index == i)));
        }
        assert!(work >= width);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}
