use super::*;

fn parse_binding_expression(text: &str, source: &str) -> Result<SyntaxTerm, ClickError> {
    binding_parser(text, source).parse_contract_expression()
}

fn binding_parser(text: &str, source: &str) -> Parser {
    let function = syntax::parse_functions_for_source(source, "bindings.c")
        .unwrap()
        .remove(0);
    let mut layouts = ProgramLayouts::default();
    layouts.register_local_bindings(&function);
    let mut parser = Parser::new(text).unwrap();
    parser.local_bindings = layouts.local_bindings;
    parser.struct_layouts = function
        .structs()
        .iter()
        .map(|(name, layout)| (name.clone(), layout.clone()))
        .collect();
    parser
}

#[test]
fn addressed_names_are_those_whose_own_address_is_written() {
    let source = "struct s { int a; int arr[2]; }; int f(int *p, int x) { struct s *r = 0; int i = 1; { int i = 2; } return i; }";
    let names = |text: &str| {
        let mut parser = binding_parser(text, source);
        parser
            .source_aliases
            .insert("u".into(), "bindings.c".into());
        parser.parse_contract_expression().expect(text);
        assert!(parser.peek().is_none(), "{text}");
        parser
            .addressed_names
            .iter()
            .map(|name| name.source_name().to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
    };
    for text in [
        "&i",
        "&(i)",
        "&*&i",
        "*(&i + 1)",
        "&f.local(1)",
        "&(f.local(2))",
        "&\"bindings.c\"::f.local(1)",
        "&u::f.local(1)",
        "&f.statement(1).local(i)",
        "(f.local(1).storage(implicit) as (int32 *))",
        "(&i)[0]",
        "load<int32>(&i)",
        "byte_offset(&i, 0)",
        "*((&i) as (int32 *))",
        "&((&i) as (struct s *))[0].a",
        "((&i) as (struct s *))[0].arr",
        "((&i) as (struct s *))->arr",
        "(byte_offset(&i, 0) as (struct s *))[0].arr",
        "(f.local(1).storage(implicit) as (struct s *))[0].arr",
    ] {
        assert_eq!(names(text), ["i"], "{text}");
    }
    assert_eq!(names("&f.parameter(1)"), ["x"]);
    for text in [
        "i",
        "f.local(1)",
        "*&i",
        "*(&i)",
        "&p[i]",
        "&*p",
        "&f.parameter(0)[0]",
    ] {
        assert!(names(text).is_empty(), "{text}");
    }
    for (text, addressed) in [
        ("((&i) as (uint8 *))[0..4]", false),
        ("*(&i)", false),
        ("*((&i) as (uint32 *))", false),
        ("((&i) as (struct s *))->arr[0..1]", true),
        ("((&i) as (struct s *))[0].arr[0..1]", true),
    ] {
        let mut parser = binding_parser(text, source);
        parser.parse_current_contract_segment().expect(text);
        assert_eq!(!parser.addressed_names.is_empty(), addressed, "{text}");
    }
}

#[test]
fn a_written_name_is_the_declarations_of_the_function_it_is_written_in() {
    let source = "int f(int *p, int x) { int i = 1; { int i = 2; } return i; }";
    let mut parser = binding_parser("", source);
    let name = |text: &str| crate::kernel::BindingName::from(text);
    parser.addressed_names = vec![name("x"), name("i"), name("x"), name("other")];
    parser.name_addressed_declarations(1, "f");
    let mut written = parser.addressed_names.clone();
    // The name before the block stays, and so does one `f` does not declare.
    assert_eq!(written.remove(0), name("x"));
    assert_eq!(written.pop(), Some(name("other")));
    let declarations = written.iter().map(|name| {
        let id = name.local_id().unwrap();
        (id.spelling().unwrap(), id.is_parameter())
    });
    assert!(declarations.eq([("i", false), ("i", false), ("x", true)]));

    parser.addressed_names = vec![name("i")];
    parser.name_addressed_declarations(0, "unknown");
    assert_eq!(parser.addressed_names, [name("i")]);
}

#[test]
fn source_declaration_selectors_resolve_the_same_typed_reference() {
    let source = "int f(int x) { int y = x; if (x) { int y = 7; } return y; }";
    let canonical = parse_binding_expression("f.local(0)", source).unwrap();
    assert_eq!(
        canonical,
        parse_binding_expression("f.statement(0).local(y)", source).unwrap()
    );
    assert_eq!(
        canonical,
        parse_binding_expression("\"bindings.c\"::f.local(0)", source).unwrap()
    );
    assert_ne!(
        canonical,
        parse_binding_expression("f.local(1)", source).unwrap()
    );
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
        crate::kernel::BindingName::Local(id),
    )) = canonical
    else {
        panic!("typed local")
    };
    assert_eq!(id.spelling(), Some("y"));
    assert_eq!(id.program_type(), Some(ProgramType::Int32));
    assert!(parse_binding_expression("f.local(99)", source).is_err());
    assert!(parse_binding_expression("f.statement(0).local(x)", source).is_err());
    assert!(parse_binding_expression("f.parameter(99)", source).is_err());
}

#[test]
fn compound_literal_occurrences_are_distinct_from_local_declarations() {
    let source = r#"
        struct pair { int padding; int value; };
        int f(void) {
            int *array = (int[]){42};
            struct pair *pair = &(struct pair){0, 42};
            int after = array[0] + pair->value;
            return after;
        }
    "#;
    let array = parse_binding_expression("f.compound_literal(0)", source).unwrap();
    let field = parse_binding_expression("f.compound_literal(1).value", source).unwrap();
    assert!(matches!(
        field,
        SyntaxTerm::Field {
            offset_bytes: crate::kernel::LayoutOffset::Bytes(4),
            ..
        }
    ));
    assert_eq!(
        array,
        parse_binding_expression("\"bindings.c\"::f.compound_literal(0)", source).unwrap()
    );
    assert_eq!(
        parse_binding_expression("f.local(4)", source).unwrap(),
        parse_binding_expression("f.statement(2).local(after)", source).unwrap()
    );
    assert!(parse_binding_expression("f.local(1)", source).is_err());
    assert!(parse_binding_expression("f.compound_literal(2)", source).is_err());

    assert_automatic_storage_reference_round_trips(
        "f.compound_literal(1).storage(lifetime, 7)",
        source,
        crate::kernel::LocalStorageInstance::Lifetime(7),
    );
}

#[test]
fn declaration_references_retain_nominal_fields_and_array_shapes() {
    let source = "struct pair { int padding; int value; }; int f(void) { int a[2][3]; struct pair p; return 0; }";
    let field = parse_binding_expression("f.local(1).value", source).unwrap();
    assert!(matches!(
        field,
        SyntaxTerm::Field {
            offset_bytes: crate::kernel::LayoutOffset::Bytes(4),
            ..
        }
    ));
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binding)) =
        parse_binding_expression("f.local(0)", source).unwrap()
    else {
        panic!("typed array binding")
    };
    assert_eq!(
        binding.program_type(),
        Some(ProgramType::Int32.array(3).array(2))
    );
    let array = parse_binding_expression("f.local(0)[1][2]", source).unwrap();
    assert!(
        matches!(array, SyntaxTerm::ArrayIndex { array_type, .. } if array_type == ProgramType::Int32.array(3).array(2))
    );
}

#[test]
fn inferred_array_bounds_replace_the_incomplete_declaration() {
    let source = "int f(void) { int a[][2] = {{1, 2}, {3, 4}, {5, 6}}; return a[2][1]; }";
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binding)) =
        parse_binding_expression("f.local(0)", source).unwrap()
    else {
        panic!("typed array binding")
    };
    assert_eq!(
        binding.program_type(),
        Some(ProgramType::Int32.array(2).array(3))
    );
}

#[test]
fn memory_field_groups_require_adjacent_slots_of_one_object() {
    fn parse(text: &str) -> Result<ContractSegment, ClickError> {
        let source = "struct pair { int a; int b; int c; int d; int *p; int items[2]; }; int f(struct pair *x, struct pair *y) { return 0; }";
        let function = syntax::parse_functions_for_source(source, "fields.c")
            .unwrap()
            .remove(0);
        let mut layouts = ProgramLayouts::default();
        layouts.register_local_bindings(&function);
        let mut parser = Parser::new(text).unwrap();
        parser.local_bindings = layouts.local_bindings;
        parser.struct_layouts = function
            .structs()
            .iter()
            .map(|(name, layout)| (name.clone(), layout.clone()))
            .collect();
        parser.parse_field_span()
    }
    let first = "f.parameter(0)";
    let range = parse(&format!("{{{first}->a, {first}->b}}")).unwrap();
    assert_eq!(
        range.start,
        crate::kernel::program_expression::int32_literal(0)
    );
    assert_eq!(
        range.end,
        crate::kernel::program_expression::int32_literal(2)
    );
    assert_eq!(range.cell_width(), Some(4));
    assert_eq!(range.cell_type(), None);
    for fields in [
        "{x->a, x->c}",
        "{x->b, x->a}",
        "{x->a, x->a}",
        "{x->a, y->b}",
        "{x->d, x->p}",
        "{x->items, x->a}",
    ] {
        let text = fields
            .replace("x->", "f.parameter(0)->")
            .replace("y->", "f.parameter(1)->");
        assert!(parse(&text).is_err(), "accepted {text}");
    }
}

#[test]
fn exact_automatic_storage_instances_have_a_surface_spelling() {
    let source = "int f(int x) { return x; }";
    for (spelling, instance) in [
        ("implicit", crate::kernel::LocalStorageInstance::Implicit),
        (
            "parameter",
            crate::kernel::LocalStorageInstance::ValueParameter,
        ),
        (
            "lifetime, 7",
            crate::kernel::LocalStorageInstance::Lifetime(7),
        ),
        ("frame, 3", crate::kernel::LocalStorageInstance::Frame(3)),
    ] {
        assert_automatic_storage_reference_round_trips(
            &format!("f.parameter(0).storage({spelling})"),
            source,
            instance,
        );
    }
}

fn assert_automatic_storage_reference_round_trips(
    text: &str,
    source: &str,
    instance: crate::kernel::LocalStorageInstance,
) {
    let expression = parse_binding_expression(text, source).unwrap();
    let Some(pointer) = expression.pointer_literal() else {
        panic!("storage pointer")
    };
    assert!(
        matches!(&pointer.address().base, crate::kernel::AddressBase::AutomaticLocal { instance: actual, .. } if actual == &instance)
    );
    let rendered = crate::surface::diagnostics::describe_contract_expression(&expression);
    let reparsed = parse_binding_expression(&rendered, source).unwrap();
    let lowered = contract_expression_as_program_expression(&reparsed).unwrap();
    let (restored, _) = crate::kernel::program_evaluate_speprogram_expression_at_state(
        &ExecutionState::new(),
        &SpecExpression::ProgramExpression(lowered),
        None,
        &PureFactContext::new(),
    )
    .unwrap();
    assert_eq!(
        restored,
        ProgramValue::Pointer(pointer.clone()),
        "{rendered}"
    );
}

#[test]
fn parameter_declaration_references_keep_pointer_field_syntax() {
    let expression = parse_binding_expression(
        "f.parameter(0)->value",
        "struct pair { int padding; int value; }; int f(struct pair *p) { return p->value; }",
    )
    .unwrap();
    assert!(matches!(
        expression,
        SyntaxTerm::Field {
            offset_bytes: crate::kernel::LayoutOffset::Bytes(4),
            ..
        }
    ));
}

#[test]
fn function_statics_keep_types_and_exact_storage_spelling() {
    let source = "struct pair { int padding; int value; int storage; }; int f(void) { static int a[2][3]; static struct pair p; return 0; }";
    let array = parse_binding_expression("f.static(0)[1][2]", source).unwrap();
    assert!(
        matches!(array, SyntaxTerm::ArrayIndex { array_type, .. } if array_type == ProgramType::Int32.array(3).array(2))
    );
    let field = parse_binding_expression("f.static(1).value", source).unwrap();
    assert!(matches!(
        field,
        SyntaxTerm::Field {
            offset_bytes: crate::kernel::LayoutOffset::Bytes(4),
            ..
        }
    ));
    let field = parse_binding_expression("f.static(1).storage", source).unwrap();
    assert!(matches!(
        field,
        SyntaxTerm::Field {
            offset_bytes: crate::kernel::LayoutOffset::Bytes(8),
            ..
        }
    ));
    let expression = parse_binding_expression("f.static(0).storage()", source).unwrap();
    let Some(pointer) = expression.pointer_literal() else {
        panic!("static address");
    };
    assert!(matches!(
        pointer.address().base,
        crate::kernel::AddressBase::StaticObject { .. }
    ));
    assert_eq!(
        crate::surface::diagnostics::describe_pointer(
            pointer.address(),
            crate::surface::ParameterBinding::default()
        ),
        "\"bindings.c\"::f.static(0).storage()"
    );
    assert!(parse_binding_expression("f.static(2)", source).is_err());
    assert!(parse_binding_expression("f.static(0).storage(frame, 1)", source).is_err());
}

#[test]
fn frontend_temporaries_have_no_declaration_selector() {
    let owner = crate::kernel::LocalFunctionId::new(Some("bindings.c".into()), "f".into());
    let temporary = crate::kernel::LocalBindingId::temporary(owner, 0);
    temporary.initialize_program_type(ProgramType::Int64);
    let mut bindings = SourceBindingIndex::default();
    bindings
        .owners
        .insert("f".into(), [Some("bindings.c".into())].into());
    bindings
        .declarations
        .insert(temporary, SourceBindingInfo::default());
    let bindings = std::sync::Arc::new(bindings);
    for selector in [
        "f.temporary(0)",
        "\"bindings.c\"::f.temporary(0)",
        "f.temporary(0).storage(lifetime, 7)",
    ] {
        let mut parser = Parser::new(selector).unwrap();
        parser.local_bindings = bindings.clone();
        assert!(
            parser.take_binding_reference(false).unwrap().is_none(),
            "{selector}"
        );
    }
}

#[test]
fn contract_result_slot_has_an_exact_surface_spelling() {
    let expression = parse_binding_expression("result.storage()", "int f(void) { return 0; }")
        .expect("typed result slot parses without a C declaration");
    let Some(pointer) = expression.pointer_literal() else {
        panic!("a typed result slot pointer")
    };
    assert_eq!(
        pointer.address().base,
        crate::kernel::AddressBase::ContractResult
    );
    assert_eq!(pointer.address().base.to_string(), "result.storage()");
    let text = crate::surface::diagnostics::describe_pointer(
        pointer.address(),
        crate::surface::ParameterBinding::default(),
    );
    assert_eq!(text, "result.storage()");
    assert_eq!(
        parse_binding_expression(&text, "int f(void) { return 0; }").unwrap(),
        expression
    );
}

#[test]
fn contract_exception_slot_has_an_exact_surface_spelling() {
    let expression = parse_binding_expression("exception.storage()", "int f(void) { return 0; }")
        .expect("typed exception slot parses without a C declaration");
    let Some(pointer) = expression.pointer_literal() else {
        panic!("a typed exception slot pointer")
    };
    assert_eq!(
        pointer.address().base,
        crate::kernel::AddressBase::ContractException
    );
    assert_eq!(pointer.address().base.to_string(), "exception.storage()");
    let text = crate::surface::diagnostics::describe_pointer(
        pointer.address(),
        crate::surface::ParameterBinding::default(),
    );
    assert_eq!(text, "exception.storage()");
    assert_eq!(
        parse_binding_expression(&text, "int f(void) { return 0; }").unwrap(),
        expression
    );
}

#[test]
fn exceptional_storage_rejects_frame_and_lifetime_arguments() {
    for spelling in [
        "exception.storage(frame, 1)",
        "exception.storage(lifetime, 1)",
        "exception.storage(1)",
    ] {
        assert!(parse_binding_expression(spelling, "int f(void) { return 0; }").is_err());
    }
}

#[test]
fn aggregate_return_storage_round_trips_the_full_frame_identity() {
    let source = "int f(void) { return 0; }";
    for frame in [0, 1, u32::MAX as u64 + 1, u64::MAX] {
        let text = format!("result.storage(frame, {frame})");
        let expression = parse_binding_expression(&text, source).unwrap();
        let Some(pointer) = expression.pointer_literal() else {
            panic!("typed return storage")
        };
        assert_eq!(
            pointer.address().base,
            crate::kernel::AddressBase::AggregateReturn { frame }
        );
        assert_ne!(
            pointer.address().base,
            crate::kernel::AddressBase::ContractResult
        );
        assert_eq!(pointer.address().base.to_string(), text);
        let raised = crate::surface::diagnostics::describe_pointer(
            pointer.address(),
            crate::surface::ParameterBinding::default(),
        );
        assert_eq!(raised, text);
        assert_eq!(
            parse_binding_expression(&raised, source).unwrap(),
            expression
        );
    }
    for invalid in [
        "result.storage(frame, -1)",
        "result.storage(frame, 18446744073709551616)",
        "result.storage(lifetime, 1)",
        "result.storage(frame)",
    ] {
        assert!(
            parse_binding_expression(invalid, source).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn an_opaque_union_field_keeps_its_declaration_and_owns_bytes() {
    let function = syntax::parse_functions_for_source(
        "union payload { int count; int *ptr; }; struct slot { int tag; union payload data; }; int f(struct slot *p) { return p->tag; }",
        "payload.c",
    ).unwrap().remove(0);
    let mut parser = Parser::new("p->data").unwrap();
    parser.struct_layouts.insert(
        "slot".to_string(),
        function.record_layout("slot").unwrap().clone(),
    );
    parser
        .names
        .program_parameter_types
        .insert("p", InterfaceType::struct_type("slot").ptr());
    let segment = parser.parse_current_contract_segment().unwrap();
    assert!(
        matches!(&segment.surface, ContractSegmentSurface::Field {ty: Some(ty), ..} if *ty == ProgramType::union_type("payload"))
    );
    assert_eq!(segment.scalar_field_value_bytes(), None);
    assert_eq!(segment.cell_type(), Some(ProgramType::UInt8));
    assert_eq!(segment.cell_width(), Some(1));
}

#[test]
fn only_contract_bindings_commit_to_a_qualified_literal_selector() {
    let mut parser = Parser::new("file::f.string_literal(").unwrap();
    let start = parser.position;
    assert!(parser.take_binding_reference(true).unwrap().is_none());
    assert_eq!(parser.position, start);
    parser
        .source_aliases
        .insert("file".into(), "bindings.c".into());
    assert!(parser.take_binding_reference(false).unwrap().is_none());
    assert_eq!(parser.position, start);
    assert!(parser.take_binding_reference(true).is_err());
}
