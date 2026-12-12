#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn continue_exit_metadata_skips_empty_enclosing_scopes() {
    for size in [4, 16, 64, 128] {
        let mut body = String::new();
        for _ in 0..size {
            body.push_str("if (1) { switch (0) { default: break; } ");
        }
        body.extend(std::iter::repeat_n('}', size));
        let source =
            format!("void scope_growth() {{ for (int32 i = 0; i < 1; i++) {{ {body} }} }}");
        let function = syntax::parse_function(&source).unwrap();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            SourceExecutionLayout::for_function(&function).unwrap()
        });
        assert!(work <= 80 * size + 300, "{size} scopes: {work}");
    }
}

#[test]
fn continue_exit_metadata_grows_with_the_locals_it_retires() {
    for size in [4, 16, 64, 128] {
        let declarations = (0..size)
            .map(|i| format!("int32 local_{i} = 0;"))
            .collect::<String>();
        let source = format!(
            "void locals_growth() {{ for (int32 i = 0; i < 1; i++) {{ {declarations} switch (i) {{ default: continue; }} }} }}"
        );
        let function = syntax::parse_function(&source).unwrap();
        let (layout, work) = crate::instrumentation::measure_deterministic_work(|| {
            SourceExecutionLayout::for_function(&function).unwrap()
        });
        let switch = *layout.data.switch_cases.first_key_value().unwrap().0;
        let continue_statement = layout.switch_case_entry(switch, 0).unwrap();
        assert_eq!(
            layout.automatic_continue_exits(continue_statement).len(),
            size,
            "the switch continue retires all {size} body locals"
        );
        assert!(work <= 80 * size + 300, "{size} locals: {work}");
    }
}

#[test]
fn nested_post_test_routing_visits_each_source_edge_once() {
    for size in [4, 16, 64] {
        let source = format!(
            "void nested_tests() {{ {} int32 x; {} }}",
            "do {".repeat(size),
            "} while (0);".repeat(size),
        );
        let function = syntax::parse_function(&source).unwrap();
        let (layout, work) = crate::instrumentation::measure_deterministic_work(|| {
            SourceExecutionLayout::for_function(&function).unwrap()
        });
        assert_eq!(layout.data.hidden_loop_tests.len(), size);
        for index in 0..size {
            let last_body_region = index + 1;
            assert_eq!(
                layout
                    .statement(last_body_region)
                    .unwrap()
                    .continuation_node,
                layout.loop_test_phase_entry(index).unwrap(),
            );
        }
        assert!(work <= 80 * size + 300, "{size} nested tests: {work}");
    }
}
