use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::surface::parser::{
    rust_reference_authority::StatedAuthority, rust_trait_objects::split_clauses, tokenizer,
};

#[test]
fn type_and_value_slots_are_indexed_once_per_signature() {
    use std::fmt::Write;
    for n in [16, 64, 256] {
        let mut signature = String::new();
        let mut types = Vec::new();
        let mut values = Vec::new();
        for i in 0..n {
            types.push(format!("T{i}"));
            values.push(Some(format!("x{i}")));
            write!(signature, "x{i}: T{i}, x{i}.T{i}, absent{i}: Other{i}, ").unwrap();
        }
        let (tokens, positions) = tokenizer::tokenize(&signature, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let (bindings, work) =
            measure_deterministic_work(|| bind(&source, &types, &values, Syntax::Rust));
        for (i, slots) in bindings.as_chunks::<12>().0.iter().enumerate() {
            assert_eq!(slots[0], Binding::Value(i));
            assert_eq!(slots[2], Binding::Type(i));
            assert_eq!(slots[4], Binding::Value(i));
            assert_eq!(slots[6], Binding::Literal);
            assert_eq!(slots[8], Binding::Local);
            assert_eq!(slots[10], Binding::Local);
        }
        assert_eq!(bindings.len(), 12 * n);
        assert!(
            (source.len()..=2 * source.len()).contains(&work),
            "n={n}, work={work}"
        );
    }
}

#[test]
fn a_nested_match_visits_each_arm_without_rescanning_child_groups() {
    for n in [16, 64, 256] {
        let body = format!(
            "{}x{}",
            "match x { Choice::Value(x) => f(x, ".repeat(n),
            "), Choice::Empty => x }".repeat(n)
        );
        let (tokens, positions) = tokenizer::tokenize(&body, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let (bound, work) =
            measure_deterministic_work(|| bind(&source, &[], &[Some("x".into())], Syntax::Rust));
        assert_eq!(bound.iter().filter(|b| **b == Binding::Value(0)).count(), 2);
        assert!(
            (source.len()..=2 * source.len()).contains(&work),
            "n={n}, work={work}"
        );
    }
}

#[test]
fn explicit_resource_clauses_do_not_rescan_other_parameters() {
    use std::fmt::Write;
    for n in [16, 64, 256] {
        let mut body = String::new();
        for i in 0..n {
            write!(
                body,
                "consumes T{i}(x{i}); views *z{i}; ensures y{i} == x{i};"
            )
            .unwrap();
        }
        let (tokens, positions) = tokenizer::tokenize(&body, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let clauses = split_clauses(&source);
        let (_, work) = measure_deterministic_work(|| {
            let index = StatedAuthority::read(&clauses);
            for i in 0..n {
                assert!(index.contains(&format!("x{i}")));
                assert!(index.contains(&format!("z{i}")));
                assert!(!index.contains(&format!("y{i}")));
                assert!(!index.contains(&format!("T{i}")));
            }
        });
        assert!(
            (source.len()..=2 * source.len()).contains(&work),
            "n={n}, work={work}"
        );
    }
}

#[test]
fn an_extern_contract_checks_each_owned_argument_and_field_once() {
    use crate::languages::{
        c::syntax::LongRank,
        interface::{InterfaceType, RecordLayout},
    };
    use crate::surface::parser::{
        rust_reference_authority::derive_reference_authority, rust_type_resources::Ownership,
    };
    use std::{collections::BTreeSet, fmt::Write};
    let cell = "Box<u64>";
    let mut boxed = "Box".to_string();
    crate::languages::rust::names::push_type_argument(&mut boxed, "u64");
    let slot = crate::languages::rust::names::path_name(&["m", "Slot"]);
    for n in [16usize, 64, 256] {
        let bytes = u32::try_from(8 * n).unwrap();
        let fields = (0..n)
            .map(|i| {
                let offset = u32::try_from(8 * i).unwrap();
                (
                    format!("f{i}"),
                    InterfaceType::UInt64(LongRank::Long),
                    offset,
                    8,
                )
            })
            .collect();
        let mut layout = RecordLayout::from_explicit_fields(fields, bytes, 8).unwrap();
        for i in 0..n {
            layout = layout.with_rust_field_type(&format!("f{i}"), boxed.clone());
        }
        let structs = BTreeMap::from([(slot.clone(), layout)]);
        // The last clause names no owner, so the check reaches it.
        for silent in [false, true] {
            let mut text = "extern fn f(w: m::Slot".to_string();
            for i in 0..n {
                write!(text, ", b{i}: {cell}").unwrap();
            }
            text.push_str(") {");
            for i in 0..n {
                write!(text, "consumes {cell}(w.f{i});").unwrap();
                if !silent || i + 1 < n {
                    write!(text, "consumes {cell}(b{i});").unwrap();
                }
            }
            text.push('}');
            let (tokens, positions) = tokenizer::tokenize(&text, None).unwrap();
            let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
            let instances = BTreeMap::new();
            let ownership = Ownership::new(&source, &structs, &instances, Default::default());
            let (result, work) = measure_deterministic_work(|| {
                derive_reference_authority(
                    &source,
                    &BTreeSet::new(),
                    &structs,
                    &BTreeMap::new(),
                    &ownership,
                )
                .map(|_| ())
            });
            assert_eq!(result.is_err(), silent, "n={n}");
            assert!(
                (source.len() / 4..=2 * source.len()).contains(&work),
                "n={n}, silent={silent}, tokens={}, work={work}",
                source.len()
            );
        }
    }
}
