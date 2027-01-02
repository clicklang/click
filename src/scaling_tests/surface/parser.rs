use super::*;

#[test]
fn linking_rust_contracts_visits_each_imported_program_item_once() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::source::SourceContainer;
    use std::fmt::Write;

    for many in [false, true] {
        let costs = [8, 32, 128].map(|n| {
            let mut source = String::new();
            for i in 0..n {
                writeln!(source, "predicate ok{i}(x: u32) {{ x == x }}").unwrap();
                if many || i == 0 {
                    writeln!(
                        source,
                        "fn api::release{i}<T>(x: T) {{ consumes T(x); requires Destruct::ready<T>(x); }}"
                    ).unwrap();
                }
            }
            let module = SourceContainer::new("api.interface.click", 0);
            let mut api = Parser::new("").unwrap();
            (api.tokens, api.positions) = tokenizer::tokenize(&source, Some(&module)).unwrap();
            let size = api.tokens.len();
            let (_, split) = measure_deterministic_work(|| {
                api.publish_rust_contracts(&module.filename).unwrap();
            });
            assert!(split >= size && split <= 2 * size);
            let mut entry = Parser::new("").unwrap();
            let (_, linked) = measure_deterministic_work(|| {
                api.object_models.rust_contracts.link(&mut entry, &BTreeMap::new());
            });
            assert_eq!(api.tokens.len() + entry.tokens.len(), size);
            assert_eq!(entry.tokens.len(), entry.positions.len());
            assert_eq!(entry.tokens.iter().filter(|t| matches!(t, Token::Ident(w) if w == "fn")).count(),
                if many { n } else { 1 });
            assert!(linked >= entry.tokens.len());
            if many {
                // Only two signatures survive a capture. One occurs
                // through an instance. Leave the other templates alone.
                let name = |s: &str| crate::languages::rust::names::path_name(&["api", s]);
                let mut selected = Parser::new("").unwrap();
                selected.locals_by_function.insert(name("release1"), Default::default());
                let instances = BTreeMap::from([(name("release3"), Default::default())]);
                let (_, work) = measure_deterministic_work(|| {
                    api.object_models.rust_contracts.link(&mut selected, &instances);
                });
                assert_eq!(work, n + selected.tokens.len());
                let names = selected.tokens.iter().filter_map(|token| match token {
                    Token::Ident(name) if name.starts_with("release") => Some(name.as_str()),
                    _ => None,
                }).collect::<Vec<_>>();
                assert_eq!(names, ["release1", "release3"]);
            }
            linked
        });
        let factor = if many { 5 } else { 1 };
        assert!(costs.windows(2).all(|w| w[1] <= factor * w[0]), "{costs:?}");
    }
}

/// The tokens `looks_like_algebraic_constructor` examines while `source`
/// parses, without the standard library.
fn constructor_lookahead_tokens(source: &str) -> usize {
    CONSTRUCTOR_LOOKAHEAD_TOKENS.with(|count| count.set(0));
    parse_file_items(source).unwrap_or_else(|error| panic!("{source}: {}", error.message()));
    CONSTRUCTOR_LOOKAHEAD_TOKENS.with(std::cell::Cell::get)
}

/// Each sample doubles the input size.
fn assert_linear(samples: &[usize]) {
    for pair in samples.windows(2) {
        assert!(
            pair[1] <= pair[0].saturating_mul(2).saturating_add(16),
            "{samples:?}"
        );
    }
}

#[test]
fn contract_primaries_do_not_retry_region_selectors() {
    for count in [8, 16, 32, 64] {
        for term in ["x", "1", "loop(1).iterations"] {
            let source = vec![term; count].join(" + ");
            let mut parser = Parser::new(&source).unwrap();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                parser.parse_contract_expression().unwrap()
            });
            assert!(parser.peek().is_none(), "{source}");
            // next() charges one unit per token. A literal or name is not
            // a region, and a loop selector should be read only once.
            assert!(work <= parser.tokens.len(), "{term} x {count}: {work}");
        }
    }
}

#[test]
fn mixed_resource_products_read_each_operand_once() {
    let work = [8, 16, 32, 64].map(|count| {
        let source = vec!["owner(p) * memory(*q)"; count].join(" * ");
        let mut parser = Parser::new(&source).unwrap();
        let (product, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.parse_contract_expression().unwrap()
        });
        assert!(parser.peek().is_none());
        // The declared call is expanded later. Its right operand already
        // needs to be a descriptor when it reaches declaration expansion.
        assert!(matches!(
            &product,
            SyntaxTerm::Multiply(_, rhs) if matches!(rhs.as_ref(), SyntaxTerm::Resource(_))
        ));
        assert!(work > 0);
        work
    });
    assert_linear(&work);
}

#[test]
fn a_resource_quantity_lookahead_stops_at_its_own_clause() {
    let work = [1, 16, 64, 256].map(|n| {
        let others = "owns page(p); ".repeat(n);
        let parser = Parser::new(&format!(
            "authority(ticket(p)); {others}produces 2 of ticket(p);"
        ))
        .unwrap();
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.quantified_resource_target_follows()
        });
        assert!(!found);
        work
    });
    assert!(
        work[0] > 0 && work.iter().all(|w| *w == work[0]),
        "{work:?}"
    );
    for target in ["page(p), 2 of ticket(p)", "of(p)", "s.of", "s->of"] {
        assert!(
            !Parser::new(target)
                .unwrap()
                .quantified_resource_target_follows()
        );
    }
    assert!(
        Parser::new("count(ticket(p)) + 1 of ticket(p);")
            .unwrap()
            .quantified_resource_target_follows()
    );
}

#[test]
fn comparison_lookahead_stops_at_its_proposition() {
    // Each `x < y` once scanned to the end of the file for a `>` followed by
    // `::`, so a file of comparisons parsed in quadratic time. A conjunction
    // stays under the parser's 512-operator nesting limit.
    let statements = [32, 64, 128, 256].map(|size| {
        let mut source = String::from("theorem many(x: Integer, y: Integer) {\n");
        for _ in 0..size {
            source.push_str("    requires x < y;\n");
        }
        source.push_str("    ensures x < y by { close(); }\n}\n");
        constructor_lookahead_tokens(&source)
    });
    assert_linear(&statements);
    let conjuncts = [32, 64, 128, 256].map(|size| {
        let chain = vec!["x < y"; size].join(" and ");
        let source = format!(
            "theorem chain(x: Integer, y: Integer) {{\n    requires {chain};\n    ensures x < y by {{ close(); }}\n}}\n"
        );
        constructor_lookahead_tokens(&source)
    });
    assert_linear(&conjuncts);
}

#[test]
fn explicit_generic_call_lookahead_is_linear_in_the_written_types() {
    let calls = [16, 32, 64, 128, 256].map(|size| {
        let chain = vec!["x < f<List<uint32>>(y >> 1)"; size].join(" and ");
        let source =
            format!("theorem many(x: uint32, y: uint32) {{ requires {chain}; ensures x == x; }}");
        constructor_lookahead_tokens(&source)
    });
    assert!(calls[0] > 0);
    assert_linear(&calls);

    let arguments = [16, 32, 64, 128, 256].map(|size| {
        let types = vec!["List<Option<uint32>>"; size].join(", ");
        let source = format!("theorem wide() {{ ensures f<{types}>() == 0; }}");
        constructor_lookahead_tokens(&source)
    });
    assert!(arguments[0] > 0);
    assert_linear(&arguments);
}

#[test]
fn typed_loads_use_the_imported_application_not_a_search_by_name() {
    use crate::kernel::{AlgebraicValueType, TypeParameterName};
    let instance = |name: &str, argument| {
        TypeParameterName::of(&crate::program_types::primitive_instance_type(
            name,
            &[AlgebraicValueType::Program(argument)],
        ))
    };
    let selected = instance("Vec", ProgramType::UInt32);
    for same_constructor in [false, true] {
        let mut samples = Vec::new();
        for count in [1, 16, 256] {
            let mut layouts = ProgramLayouts::default();
            layouts.rust_enum_types.insert("selected".into(), selected);
            for i in 0..count {
                let name = format!("Other{i}");
                let argument = ProgramType::Parameter(TypeParameterName::intern(&name));
                let ty = instance(if same_constructor { "Vec" } else { &name }, argument);
                layouts.rust_enum_types.insert(name, ty);
            }
            let mut parser =
                Parser::with_program_layouts("load<Vec<uint32>>(p)", layouts, None).unwrap();
            parser.language = SourceLanguage::Rust;
            let (load, work) = crate::instrumentation::measure_deterministic_work(|| {
                parser.take_typed_load_head().unwrap().unwrap()
            });
            assert_eq!(load.value_type, ProgramType::Parameter(selected));
            samples.push(work);
        }
        assert_eq!(samples, vec![samples[0]; 3]);
    }
}

#[test]
fn generic_results_select_the_imported_element_by_its_carrier() {
    use crate::kernel::{AlgebraicValueType, TypeParameterName};

    let instance = |name: &str, argument| {
        TypeParameterName::of(&crate::program_types::primitive_instance_type(
            name,
            &[argument],
        ))
    };
    let item = instance("Item", AlgebraicValueType::Program(ProgramType::UInt32));
    let selected = instance("Shelf", item.algebraic_type().value_type());
    let work = [1, 16, 256].map(|count| {
        let mut layouts = ProgramLayouts::default();
        layouts.rust_enum_types.insert("item".into(), item);
        layouts.rust_enum_types.insert("selected".into(), selected);
        for i in 0..count {
            let name = format!("Other{i}");
            let other = instance("Item", AlgebraicValueType::Parameter(name.clone()));
            let shelf = instance("Shelf", other.algebraic_type().value_type());
            layouts.rust_enum_types.insert(format!("items{i}"), shelf);
            layouts.rust_enum_types.insert(name, other);
        }
        let mut parser = Parser::with_program_layouts(
            "function pick<I, T>(index: I, source: Shelf<T>) -> T;",
            layouts,
            None,
        )
        .unwrap();
        parser.language = SourceLanguage::Rust;
        parser.index_algebraic_variant_fields();
        parser
            .names
            .program_parameter_types
            .insert("xs", InterfaceType::Parameter(selected).ptr());
        let source = SyntaxTerm::ProgramExpression(ProgramExpression::Load(Box::new(
            ProgramExpression::Variable("xs".into()),
        )));
        let call = SyntaxTerm::Call {
            name: "pick".into(),
            arguments: vec![SyntaxTerm::Binding("i".into()), source].into(),
        };
        let (ty, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.contract_place_type(&call)
        });
        assert_eq!(ty, Some(InterfaceType::Parameter(item)));
        work
    });
    assert!(work[0] > 0);
    assert_eq!(work, [work[0]; 3]);
}

#[test]
fn literal_reference_parsing_shares_the_source_index_as_other_literals_grow() {
    let mut samples = Vec::new();
    for count in [1, 16, 256] {
        let mut layouts = ProgramLayouts::default();
        for ordinal in 0..count {
            let id = crate::kernel::StringLiteralId::new("f", ordinal);
            let pointer = crate::kernel::SymbolicMemory::string_literal_pointer(&id, b"x\0");
            std::sync::Arc::make_mut(&mut layouts.string_literal_values).insert(
                id,
                ProgramValue::typed_pointer(pointer, ProgramType::UInt8.ptr()),
            );
        }
        std::sync::Arc::make_mut(&mut layouts.string_literal_owners)
            .insert("f".into(), BTreeSet::from([None]));
        let index = layouts.string_literal_values.clone();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut parser =
                Parser::with_program_layouts("f.string_literal(0)", layouts, None).unwrap();
            assert!(std::sync::Arc::ptr_eq(
                &index,
                &parser.string_literal_values
            ));
            parser.parse_contract_expression().unwrap()
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn compound_literal_selector_uses_the_declaration_index() {
    let work = [1, 16, 256].map(|count| {
        let owner = crate::kernel::LocalFunctionId::new(None, "f".into());
        let mut layouts = ProgramLayouts::default();
        let bindings = std::sync::Arc::make_mut(&mut layouts.local_bindings);
        bindings.owners.insert("f".into(), BTreeSet::from([None]));
        for ordinal in 0..count {
            bindings.declarations.insert(
                crate::kernel::LocalBindingId::compound_literal(owner.clone(), ordinal),
                SourceBindingInfo {
                    ty: Some(crate::kernel::ProgramType::struct_type("example")),
                },
            );
        }
        let index = layouts.local_bindings.clone();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut parser =
                Parser::with_program_layouts("f.compound_literal(0)", layouts, None).unwrap();
            assert!(std::sync::Arc::ptr_eq(&index, &parser.local_bindings));
            parser.parse_contract_expression().unwrap()
        });
        work
    });
    assert!(
        work.iter().all(|sample| *sample <= work[0] + 16),
        "{work:?}"
    );
}

#[test]
fn static_declaration_preparation_is_linear_and_selector_lookup_is_indexed() {
    for size in [1usize, 16, 256] {
        let mut source = String::new();
        for i in 0..size {
            source.push_str(&format!("static int32 global_{i} = {i};\n"));
        }
        for i in 0..size {
            source.push_str(&format!(
                "int32 function_{i}(void) {{ static int32 local = {i}; return local; }}\n"
            ));
        }
        let unit = syntax::parse_translation_unit_for_source(
            &source,
            "statics.c",
            &crate::languages::c::source::ExpandedLineMap::empty(),
        )
        .unwrap();
        let (layouts, preparation) = crate::instrumentation::measure_deterministic_work(|| {
            let mut layouts = ProgramLayouts::default();
            layouts.register_file_static_bindings(&unit);
            for function in &unit.functions {
                layouts.register_local_bindings(function);
            }
            layouts
        });
        assert!(
            preparation >= 2 * size && preparation <= 6 * size + 8,
            "{size}: {preparation}"
        );
        let (expression, lookup) = crate::instrumentation::measure_deterministic_work(|| {
            let mut parser = Parser::new("\"statics.c\"::static(0)").unwrap();
            parser.local_bindings = layouts.local_bindings.clone();
            parser.parse_contract_expression().unwrap()
        });
        let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Static(id),
        )) = expression
        else {
            panic!("static selector");
        };
        assert_eq!(id.spelling(), "global_0");
        assert_eq!(lookup, 9, "selector work changed at size {size}");
    }
}

/// Parenthesized field expressions recover nominal types from the selected
/// path. Record width and unrelated declarations do not enter that query.
#[test]
fn embedded_field_identity_uses_only_its_explicit_path() {
    use crate::languages::interface::RecordLayout;
    fn fixture(depth: usize, unrelated: usize) -> (Parser, SyntaxTerm) {
        let leaf = RecordLayout::from_explicit_fields(
            vec![("data".into(), InterfaceType::Int32.ptr(), 0, 8)],
            8,
            8,
        )
        .unwrap();
        let mut layouts = BTreeMap::from([("Leaf".to_string(), leaf.clone())]);
        let mut previous = "Leaf".to_string();
        let mut bytes = 8;
        for level in 0..depth {
            let name = format!("Level{level}");
            let mut fields = vec![(
                "inner".into(),
                InterfaceType::struct_type(&previous),
                0,
                bytes,
            )];
            for index in 0..unrelated {
                fields.push((
                    format!("unrelated{index}"),
                    InterfaceType::Int32,
                    bytes + index as u32 * 4,
                    4,
                ));
            }
            bytes = (bytes + unrelated as u32 * 4).div_ceil(8) * 8;
            let layout = RecordLayout::with_structs_for_test(fields, bytes, 8, &layouts).unwrap();
            layouts.insert(name.clone(), layout);
            previous = name;
        }
        for index in 0..unrelated {
            layouts.insert(format!("Unrelated{index}"), leaf.clone());
        }
        let mut parser = Parser::new_with_layouts("", layouts, BTreeMap::new()).unwrap();
        parser
            .names
            .spec_types
            .insert("object", InterfaceType::struct_type(&previous).ptr());
        let mut expression = SyntaxTerm::Binding("object".into());
        for _ in 0..depth {
            expression = SyntaxTerm::Field {
                base: Box::new(expression),
                field: "inner".into(),
                field_type: None,
                lowered: ProgramExpression::value(ProgramValue::Void),
                offset_bytes: crate::kernel::LayoutOffset::Bytes(0),
            };
        }
        (parser, expression)
    }
    let mut fixed = Vec::new();
    for unrelated in [0, 16, 64, 256] {
        let (parser, expression) = fixture(2, unrelated);
        let (identity, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.contract_expression_struct_name(&expression)
        });
        assert_eq!(identity, Some("Leaf"));
        fixed.push(work);
        let layout = parser.struct_layouts.get("Level1").unwrap();
        let (path, lookup) = crate::instrumentation::measure_deterministic_work(|| {
            layout.embedded_struct_field(0, "Level0")
        });
        assert_eq!(path.unwrap(), "inner");
        assert_eq!(lookup, 1, "embedded receiver lookup at width {unrelated}");
        assert!(layout.embedded_struct_field(8, "Level0").is_none());
        assert!(layout.embedded_struct_field(0, "Unrelated0").is_none());
    }
    assert!(
        fixed[0] > 0 && fixed.iter().all(|work| *work == fixed[0]),
        "unrelated input: {fixed:?}"
    );
    for depth in [1, 4, 16, 64] {
        let (parser, expression) = fixture(depth, 0);
        let (identity, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.contract_expression_struct_name(&expression)
        });
        assert_eq!(identity, Some("Leaf"));
        let layout = parser
            .struct_layouts
            .get(&format!("Level{}", depth - 1))
            .unwrap();
        let (_, lookup) = crate::instrumentation::measure_deterministic_work(|| {
            let mut layout = layout;
            for level in (0..depth).rev() {
                let target = if level == 0 {
                    "Leaf".to_owned()
                } else {
                    format!("Level{}", level - 1)
                };
                assert_eq!(layout.embedded_struct_field(0, &target), Some("inner"));
                layout = parser.struct_layouts.get(&target).unwrap();
            }
        });
        assert_eq!(lookup, depth, "embedded receiver path at depth {depth}");
        assert!(
            work >= depth && work <= 8 * (depth + 1),
            "depth {depth}: {work}"
        );
    }
}

#[test]
fn qualified_function_address_uses_only_the_selected_definition() {
    use crate::kernel::ProgramType;
    let signature = ProgramType::function_pointer_signature(ProgramType::Int32, &[]);
    let samples = [1, 16, 256].map(|size| {
        let mut parser = Parser::new("&selected::helper").unwrap();
        for index in 0..size {
            let source = format!("unit{index}.c");
            parser
                .source_aliases
                .insert(format!("unit{index}"), source.clone());
            // Both other definitions with this name and unrelated names in the same unit.
            for key in [
                (source, "helper".into()),
                ("unit0.c".into(), format!("other{index}")),
            ] {
                parser.qualified_functions.insert(
                    key,
                    QualifiedFunction {
                        execution: format!("helper{index}"),
                        signature: Some(signature),
                    },
                );
            }
        }
        parser
            .source_aliases
            .insert("selected".into(), "unit0.c".into());
        let (term, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.parse_contract_expression().unwrap()
        });
        assert_eq!(
            crate::surface::contract_expression_function_address(&term),
            Some("helper0")
        );
        work
    });
    assert!(
        samples[0] > 0 && samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn machine_context_checks_each_operand_once_even_on_a_late_mismatch() {
    use crate::instrumentation::measure_deterministic_work;
    let _session = crate::kernel::VerificationSession::enter();
    let expected = ClickType::Program(InterfaceType::UInt8);
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut parser = Parser::new("").unwrap();
        for index in 0..size {
            parser.bind_let_operand(format!("other{index}"), Some(&expected), None);
        }
        let cost = |width, conflict| {
            let mut expression = SyntaxTerm::Binding("x".into());
            for _ in 1..width {
                expression = SyntaxTerm::Add(
                    Box::new(expression),
                    Box::new(SyntaxTerm::IntegerLiteral("1".into())),
                );
            }
            let (result, work) = measure_deterministic_work(|| {
                let SyntaxTerm::MachineContext(ty, inner) = parser
                    .integer_type_context(expression, expected.clone())
                    .unwrap()
                else {
                    panic!("a machine context retained its format");
                };
                let mut visits = 0;
                let checked = crate::surface::machine_context::check(ty, &inner, |_| {
                    visits += 1;
                    Ok(Some(if conflict && visits == width {
                        ClickType::Program(InterfaceType::Int8)
                    } else {
                        expected.clone()
                    }))
                });
                assert_eq!(visits, width);
                checked
            });
            assert_eq!(result.is_err(), conflict);
            work
        };
        samples.push((cost(4, false), cost(size, false), cost(size, true)));
    }
    for pair in samples.windows(2) {
        let [(small, valid, invalid), (next, larger, later)] = pair else {
            unreachable!()
        };
        assert_eq!(small, next);
        for (&a, &b) in [(valid, larger), (invalid, later)] {
            assert!(a > 0 && a < b && b <= 5 * a, "{samples:?}");
        }
    }
}

#[test]
fn machine_context_checks_a_pointer_difference_without_retyping_its_offsets() {
    use crate::instrumentation::measure_deterministic_work;
    let _session = crate::kernel::VerificationSession::enter();
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let pointer = || SyntaxTerm::Binding("p".into());
        let mut end = pointer();
        for _ in 0..size {
            end = SyntaxTerm::Add(Box::new(end), Box::new(SyntaxTerm::Binding("i".into())));
        }
        let distance = SyntaxTerm::Subtract(Box::new(end), Box::new(pointer()));
        let mut parser = Parser::new("").unwrap();
        let pointer_type = ClickType::Program(InterfaceType::UInt8.ptr());
        parser.bind_let_operand("p", Some(&pointer_type), None);
        let signed = InterfaceType::Int64(LongRank::Long);
        let (prepared, preparation) = measure_deterministic_work(|| {
            parser
                .integer_type_context(distance, ClickType::Program(signed))
                .unwrap()
        });
        let SyntaxTerm::MachineContext(_, distance) = prepared else {
            unreachable!()
        };
        let check = |ty| {
            let mut visits = 0;
            let result = crate::surface::machine_context::check(ty, &distance, |operand| {
                visits += 1;
                let SyntaxTerm::Binding(name) = operand else {
                    panic!("only independent operands need a lookup")
                };
                Ok(Some(ClickType::Program(if name == "p" {
                    InterfaceType::UInt8.ptr()
                } else {
                    InterfaceType::Int32
                })))
            });
            assert_eq!(visits, size + 2);
            result
        };
        let (result, cost) = measure_deterministic_work(|| check(signed));
        result.unwrap();
        assert!(
            check(InterfaceType::UInt64(LongRank::Long))
                .unwrap_err()
                .contains("has type `int64`")
        );
        costs.push(preparation + cost);
    }
    for pair in costs.windows(2) {
        assert!(
            pair[0] > 0 && pair[0] < pair[1] && pair[1] <= 5 * pair[0],
            "{costs:?}"
        );
    }
}

#[test]
fn outer_field_uses_the_current_instance_in_a_nested_scope() {
    let work = [16, 64, 256, 1024].map(|depth| {
        let mut parser = Parser::new("outer.model").unwrap();
        parser.proof_nesting = 1;
        let instance = |i| {
            let id = InstanceId::from_variable(Variable(i));
            (
                crate::kernel::ResourceBinder::Instance(id),
                "Path".to_string(),
            )
        };
        for i in 1..=depth {
            parser.names.bind_instance(format!("other{i}"), instance(i));
            parser
                .names
                .bind_instance("outer".into(), instance(depth + i));
        }
        let (term, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.parse_contract_expression().unwrap()
        });
        let SyntaxTerm::ResourceField(access) = term else {
            panic!("expected an instance field");
        };
        assert_eq!(access.identity.instance(), instance(2 * depth).0.instance());
        assert_eq!(access.field, "model");
        work
    });
    assert!(
        work[0] > 0 && work.windows(2).all(|w| w[0] == w[1]),
        "{work:?}"
    );
}

/// Each instance finds its generic function, its trait method and its own
/// contract by name: more instances beside more unrelated functions cost
/// their sum, not their product.
#[test]
fn completing_generic_instances_does_not_scan_the_functions_for_each() {
    for (count, unrelated) in [(1, 16), (1, 256), (16, 256), (64, 256), (256, 256)] {
        let source = (0..unrelated)
            .map(|i| format!("extern int32 other{i}(int32 x) {{ ensures result == x; }}\n"))
            .chain(["int32 generic(int32 x) { ensures result == x; }\n".to_string()])
            .collect::<String>();
        let mut blocks = parse_file_items(&source)
            .unwrap()
            .function_blocks()
            .to_vec();
        let instances = (0..count)
            .map(|i| {
                let int = InterfaceType::Int32;
                (
                    format!("at{i}"),
                    "generic".into(),
                    vec![int],
                    int,
                    None,
                    false,
                )
            })
            .collect();
        let implementations = (0..count)
            .map(|i| (format!("at{i}"), format!("other{}", i % unrelated)))
            .collect();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            complete_generic_instances(
                instances,
                &implementations,
                &BTreeMap::new(),
                &mut blocks,
                &mut BTreeMap::new(),
            )
        });
        result.unwrap();
        assert_eq!(blocks.len(), unrelated + 1 + count);
        assert_eq!(work, unrelated + 1 + count);
    }
}

/// A function whose blocks each hide the global `s` with a local of another
/// struct, and the statements before and inside each block.
#[test]
fn contested_names_build_once_and_resolve_by_statement() {
    let samples = [8, 32, 128].map(|count| {
        let mut source = String::from(
            "struct pair { int a; int b; }; struct rev { int b; int a; };\nstruct pair s;\nint f(void) { int u;",
        );
        for _ in 0..count {
            source.push_str("u = 1; { struct rev s; s.a = 1; s.b = 2; }");
        }
        source.push_str("return u; }");
        let function = crate::languages::c::syntax::parse_function(&source).unwrap();
        let (locals, build) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionLocals::for_function(&function)
        });
        let names = locals.statement_names.as_ref().unwrap();
        let point = |path: Vec<usize>| ProgramPointRef {
            region: CodeRegionRef::Path(path.into_iter().map(SourcePathStep::Statement).collect()),
            kind: ProgramPointKind::Entry,
        };
        let (_, resolve) = crate::instrumentation::measure_deterministic_work(|| {
            for block in 0..count {
                for (path, local) in [
                    (vec![2 * block + 1], false),
                    (vec![2 * block + 2, 1], true),
                ] {
                    let (region, scope) = names.statement(&point(path)).unwrap();
                    let meaning = names.local(region, scope, "s").unwrap();
                    assert_eq!(meaning.is_some(), local);
                }
            }
        });
        (count, build, resolve)
    });
    for (count, build, resolve) in samples {
        assert!(build <= 64 * count, "{samples:?}");
        assert!(resolve <= 16 * count, "{samples:?}");
    }
}

/// The work of parsing `script` in a function whose `scopes` blocks hide each
/// of `names` globals with a local of another struct.
fn contested_step_work(names: usize, scopes: usize, script: &str) -> usize {
    contested_object_step_work("struct pair s#;", "struct rev s#;", names, scopes, script)
}

/// [`contested_step_work`] for objects declared as `global` and `local`, with
/// `#` for each number.
fn contested_object_step_work(
    global: &str,
    local: &str,
    names: usize,
    scopes: usize,
    script: &str,
) -> usize {
    let mut source = String::from("struct pair { int a; int b; }; struct rev { int b; int a; };\n");
    for name in 0..names {
        source.push_str(&global.replace('#', &name.to_string()));
    }
    source.push_str("int f(void) { int u; u = 0;");
    for _ in 0..scopes {
        source.push_str("{ ");
        for name in 0..names {
            source.push_str(&local.replace('#', &name.to_string()));
            source.push_str(" u = 1; ");
        }
        source.push_str("} u = 1;");
    }
    source.push_str("return u; }");
    let function = crate::languages::c::syntax::parse_function(&source).unwrap();
    let mut parser = Parser::new(script).unwrap();
    parser.reference_binding_function = Some("f".into());
    parser.locals_by_function =
        BTreeMap::from([("f".to_owned(), FunctionLocals::for_function(&function))]);
    let tokens = parser.tokens.len();
    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
        while parser.peek().is_some() {
            parser.parse_proof_tactic().unwrap();
        }
    });
    // The first read finds the names; each meaning then has its own.
    assert!(work >= 3 * tokens, "{work} for {tokens} tokens");
    work
}

/// A step that names contested objects is read once for each combination of
/// objects, however deeply its proof nests and however many scopes repeat one.
#[test]
fn contested_steps_are_read_once_for_each_meaning() {
    let step = "have s0.a == s0.b by { close(); }";
    assert_linear(
        &[16, 32, 64].map(|count| contested_step_work(1, 1, &vec![step; count].join("\n"))),
    );
    assert_linear(&[4, 8, 16].map(|depth| {
        let mut script = String::from("have s0.a == s0.b by { close(); }");
        for _ in 0..depth {
            script = format!("have s0.a == s0.b by {{ {script} }}");
        }
        contested_step_work(1, 1, &script)
    }));
    assert_linear(&[8, 16, 32].map(|scopes| contested_step_work(1, scopes, step)));
    // A header of a step that runs C is read once for each meaning too, and
    // its nested steps only once, however deeply they nest.
    for (open, close) in [
        ("if s0.a == s0.b {", "} else { }"),
        ("match s0.a { Kind::Only => {", "} }"),
        (
            "cases { s0.a == s0.b => {",
            "} s0.a == s0.a => { close(); } }",
        ),
        (
            "loop { decreases u; invariant s0.a == s0.b; maintain by {",
            "} }",
        ),
    ] {
        assert_linear(&[3, 6, 12].map(|depth| {
            let script = format!("{}{step}{}", open.repeat(depth), close.repeat(depth));
            contested_step_work(1, 1, &script)
        }));
    }
    let chain =
        |links: usize| "if s0.a == s0.b { } else { ".repeat(links) + step + &"}".repeat(links);
    assert_linear(&[4, 8, 16].map(|links| contested_step_work(1, 1, &chain(links))));
    // The same for statics that hide the global.
    assert_linear(&[8, 16, 32].map(|scopes| {
        contested_object_step_work("struct pair s#;", "static struct rev s#;", 1, scopes, step)
    }));
    // Locals declared one after another give a step that reads all of them
    // one combination for each declaration, and a reading of its length for
    // each combination.
    let work = [2, 4, 8, 16].map(|names| {
        let reads = (0..names)
            .map(|name| format!("s{name}.a == s{name}.b"))
            .collect::<Vec<_>>()
            .join(" and ");
        let step = format!("have {reads} by {{ close(); }}");
        contested_step_work(names, 1, &step)
    });
    for pair in work.windows(2) {
        assert!(pair[1] <= 4 * pair[0], "{work:?}");
    }
    // The same when every reading but one fails to parse, each at another
    // name: the step reads the first half as locals and the rest as globals.
    let work = [2, 4, 8, 16].map(|names| {
        let reads = (0..names)
            .map(|name| match name < names / 2 {
                true => format!("s{name}[1].a == 0"),
                false => format!("s{name}[1] == 0"),
            })
            .collect::<Vec<_>>()
            .join(" and ");
        let step = format!("have {reads} by {{ close(); }}");
        contested_object_step_work("int s#[2];", "struct pair s#[2];", names, 1, &step)
    });
    for pair in work.windows(2) {
        assert!(pair[1] <= 4 * pair[0], "{work:?}");
    }
}

/// A whole-record read pays for the fields of the selected constructor.
/// Physical order, generic arguments and unrelated records vary independently.
#[test]
fn record_value_reads_follow_the_constructor_and_index_the_layout() {
    use crate::kernel::{
        AlgebraicType, AlgebraicValueType, AlgebraicVariantType, TypeParameterName,
    };
    use crate::languages::interface::RecordLayout;
    let sample = |width: u32, unrelated: usize| {
        let word = AlgebraicValueType::Program(ProgramType::UInt32);
        let ty = AlgebraicType::with_imports(
            "Row".into(),
            vec![word.clone()],
            vec![AlgebraicVariantType {
                name: "Row".into(),
                fields: vec![word; width as usize],
            }]
            .into(),
            [],
        )
        .unwrap();
        let carrier = TypeParameterName::of(&ty);
        let keys = (0..width).map(|i| format!("f{i}")).collect::<Vec<_>>();
        let mut layout = RecordLayout::from_explicit_fields(
            keys.iter()
                .rev()
                .zip(0u32..)
                .map(|(name, index)| (name.clone(), InterfaceType::UInt32, 4 * index, 4))
                .collect(),
            width * 4,
            4,
        )
        .unwrap();
        layout.bind_product(carrier, keys.clone()).unwrap();
        let mut parser = Parser::new("").unwrap();
        for i in 0..unrelated {
            parser
                .struct_layouts
                .insert(format!("Other{i}"), layout.clone());
        }
        parser.struct_layouts.insert("selected".into(), layout);
        let place = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("p".into()));
        let (term, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.struct_value_expression(place, "selected").unwrap()
        });
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            arguments,
            ..
        } = term
        else {
            panic!("expected a product");
        };
        assert_eq!(
            Some(algebraic_type),
            AlgebraicTypeApplication::of_enum_interface_type(InterfaceType::Parameter(carrier))
        );
        assert!(parser.struct_value_types.is_empty());
        assert_eq!(arguments.len(), keys.len());
        for ((expected, offset), value) in keys.iter().zip((0..width).rev()).zip(arguments) {
            let SyntaxTerm::Field {
                field,
                offset_bytes,
                ..
            } = value
            else {
                panic!("expected a field read");
            };
            assert_eq!(expected, &field);
            assert_eq!(offset_bytes.bytes(), Some(4 * offset));
        }
        work
    };
    let fixed = sample(4, 0);
    let samples = [16, 32, 64, 128].map(|size| {
        assert_eq!(sample(4, size as usize), fixed);
        let work = sample(size, 0);
        assert!(work >= size as usize);
        work
    });
    assert_linear(&samples);
}

/// The spelling `v` can name different owners. An entry read sees the
/// parameter by reference. A read after shadowing sees a by-value local.
#[test]
fn indexed_projections_use_the_receiver_in_scope() {
    use crate::kernel::{AlgebraicValueType, TypeParameterName};
    use crate::languages::rust::standard_library::indexed_owner;
    let instance = |name| {
        InterfaceType::Parameter(TypeParameterName::of(
            &crate::program_types::primitive_instance_type(
                name,
                &[AlgebraicValueType::Program(ProgramType::UInt32)],
            ),
        ))
    };
    let outer = instance("Vec").ptr();
    let inner = instance("VecDeque");
    for (expression, length) in [("v.len()", true), ("v[0u64]", false)] {
        for (shadowed, owner) in [(false, "Vec"), (true, "VecDeque")] {
            let owner = indexed_owner(owner).unwrap();
            let work = [1, 16, 256].map(|count| {
                let mut parser = Parser::new(expression).unwrap();
                parser.language = SourceLanguage::Rust;
                parser.reference_binding_function = Some("f".into());
                parser.names.program_parameter_types.insert("v", outer);
                let mut types = BTreeMap::from([("v".into(), inner)]);
                types.extend((0..count).map(|n| (format!("other{n}"), inner)));
                parser.locals_by_function.insert(
                    "f".into(),
                    FunctionLocals {
                        types: types.into(),
                        declared: BTreeMap::from([("v".into(), Some(inner))]).into(),
                        ..Default::default()
                    },
                );
                if shadowed {
                    parser.name_scope.set(ReadScope::StepReading);
                    parser.step_meanings.insert("v".into(), inner);
                }
                let (term, work) = crate::instrumentation::measure_deterministic_work(|| {
                    parser.parse_contract_expression().unwrap()
                });
                let SyntaxTerm::Call { name, arguments } = term else {
                    panic!("expected an indexed projection");
                };
                assert_eq!(name, if length { owner.length } else { owner.element });
                assert_eq!(
                    matches!(
                        &arguments[0],
                        SyntaxTerm::ProgramExpression(ProgramExpression::Load(_))
                    ),
                    !shadowed
                );
                work
            });
            assert!(work[0] > 0);
            assert_eq!(work, [work[0]; 3]);
        }
    }
}
