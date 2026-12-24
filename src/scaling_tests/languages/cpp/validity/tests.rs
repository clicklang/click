// Scaling tests of `src/languages/cpp/validity.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn metadata_work_scales_with_nodes_and_aliases_without_outer_environments() {
    let sources = BTreeSet::from(["fixture.cpp".into(), "types.hpp".into()]);
    for size in [4, 32, 256, 1024] {
        let statement = json!({"kind":"return_call","callee":reference(),"arguments":call_arguments(),"value_type":ty(),"cleanups":[cleanup()],"span":span()});
        let function = fixture(Value::Array(vec![statement; size]));
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            check_function(&function, "fixture.cpp", &sources)
        });
        result.unwrap();
        // Two of these are the nested call's inputs and its sibling, read to
        // decide whether their order matters.
        assert_eq!(work, 4 + 18 * size);
    }
    // Type wrappers and aliases are structural; widths and pointee support
    // are left to the semantic validator. Alias origin still matters.
    let mut value_type = ty();
    value_type["source_aliases"][0]["span"]["file"] = json!("types.hpp");
    let value_type: CppType = serde_json::from_value(
        json!({"kind":"lvalue_reference","pointee":{"kind":"pointer","pointee":value_type}}),
    )
    .unwrap();
    value_type.validate_aliases_in(&sources).unwrap();
    assert!(
        value_type
            .validate_aliases_in(&BTreeSet::from(["fixture.cpp".into()]))
            .is_err()
    );
    let mut cyclic = ty();
    let duplicate = cyclic["source_aliases"][0].clone();
    cyclic["source_aliases"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    let cyclic: CppType = serde_json::from_value(cyclic).unwrap();
    assert!(
        cyclic
            .validate_aliases_in(&sources)
            .unwrap_err()
            .contains("cycle")
    );
}

#[test]
fn pointer_qualification_metadata_costs_only_its_explicit_nodes() {
    let sources = BTreeSet::from(["fixture.cpp".into()]);
    for size in [1, 16, 256, 1024] {
        let pointer = json!({"kind":"pointer","pointee":ty()});
        let mut qualified = pointer.clone();
        qualified["pointee"]["is_const"] = true.into();
        let cast = json!({"kind":"pointer_qualification", "value":{"kind":"null_pointer", "value_type":pointer, "span":span()}, "value_type":qualified, "span":span()});
        let statement = json!({"kind":"return", "value":cast, "cleanups":[], "span":span()});
        let function = fixture(Value::Array(vec![statement; size]));
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            check_function(&function, "fixture.cpp", &sources)
        });
        result.unwrap();
        assert!(work >= size && work <= 24 * size + 16, "{size}: {work}");
    }
}

#[test]
fn argument_order_check_reads_each_sibling_and_exposure_once() {
    let sources = BTreeSet::from(["fixture.cpp".into()]);
    let place = |name: String| json!({"declaration_id":name.clone(),"name":name,"span":span()});
    let mut per_statement = Vec::new();
    for size in [4, 32, 256, 1024] {
        // `g(loaded, h(&exposed))`, over distinct locals.
        let body = (0..size)
            .map(|index| {
                let loaded = json!({"kind":"load","place":place(format!("loaded{index}")),"value_type":ty(),"span":span()});
                let exposed = json!({"kind":"reference","place":place(format!("exposed{index}"))});
                json!({"kind":"return_call","callee":reference(),"arguments":[
                    {"kind":"value","value":loaded},
                    {"kind":"call","callee":reference(),"arguments":[exposed],"value_type":ty(),"span":span()}
                ],"value_type":ty(),"cleanups":[],"span":span()})
            })
            .collect::<Vec<_>>();
        let function = fixture(Value::Array(body));
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            check_function(&function, "fixture.cpp", &sources)
        });
        result.unwrap();
        assert_eq!((work - 4) % size, 0, "{size}: {work}");
        per_statement.push((work - 4) / size);
    }
    assert!(
        per_statement.windows(2).all(|pair| pair[0] == pair[1]),
        "{per_statement:?}"
    );
}
