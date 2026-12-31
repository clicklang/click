use super::*;

fn bind(source: &str, bindings: &[(&str, &str)]) -> Result<Projections, ClickError> {
    let mut parser = Parser::new(source)?;
    let mut selections = Selections::default();
    for &(id, operation) in bindings {
        selections.nodes.insert(
            id.to_owned(),
            Selection::Contract {
                operation: operation.into(),
                receiver: "item".into(),
                resource: "State".into(),
            },
        );
    }
    let file = parser.parse_file_items(&[])?;
    selections.bind(&parser, file.function_blocks())
}

fn applied(table: &Projections, name: &str, argument: &str) -> SyntaxProposition {
    let argument = SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
        crate::kernel::BindingName::Named(argument.into()),
    ));
    table[name].at(&argument).unwrap().expect("a guard")
}

#[test]
fn composition_preserves_negation_and_disjunction_and_excludes_postconditions() {
    let projections = bind(
        "
        extern void cleanup(int32 item) {
            requires item > 0;
            requires item < 20;
            ensures false;
        }
        extern void empty(int32 item) { ensures true; }
        extern void release(int32 item) {
            requires nothing(item) and (not valid(item + 1) or valid(item + 2));
        }",
        &[
            ("release_guard", "release"),
            ("nothing", "empty"),
            ("valid", "cleanup"),
        ],
    )
    .unwrap();
    let guard = applied(&projections, "release_guard", "x");
    let SyntaxProposition::And(empty, choices) = guard else {
        panic!("{guard:?}")
    };
    assert_eq!(*empty, bool_truth(bool_literal(true)));
    let SyntaxProposition::Or(first, second) = *choices else {
        panic!("{choices:?}")
    };
    let SyntaxProposition::Not(first) = *first else {
        panic!("{first:?}")
    };
    for (p, offset) in [(first, "1"), (second, "2")] {
        assert!(matches!(*p, SyntaxProposition::And(..)));
        let rendered = diagnostics::describe_click_proposition(&p);
        assert_eq!(rendered.matches("x").count(), 2, "{rendered}");
        assert!(
            rendered.contains(offset) && rendered.contains("20"),
            "{rendered}"
        );
        assert!(
            !rendered.contains("false") && !rendered.contains("item"),
            "{rendered}"
        );
    }
}

#[test]
fn only_a_vacuous_projection_can_remove_an_enclosing_implication() {
    let table = bind(
        "extern void empty(int32 item) { ensures true; }
         extern void cleanup(int32 item) {
             requires forall (i: int32) { i < item implies nothing(i) };
             requires item == 0 implies true;
         }",
        &[("nothing", "empty"), ("valid", "cleanup")],
    )
    .unwrap();
    assert!(matches!(
        applied(&table, "valid", "x"),
        SyntaxProposition::Implies(_, _)
    ));
}

#[test]
fn a_nested_projection_does_not_capture_its_payload_or_lose_an_extra_clause() {
    let projections = bind(
        "
        extern void cleanup(int32 item) {
            requires forall (i: int32) { i == 0 implies item == i };
        }
        extern void consume(int32 item) {
            requires forall (i: int32) { i >= 0 implies valid(item + i) };
            requires false;
        }",
        &[("valid", "cleanup"), ("all_valid", "consume")],
    )
    .unwrap();
    let guard = applied(&projections, "all_valid", "i");
    let mut free = BTreeSet::new();
    lowering::collect_click_proposition_referenced_names(&guard, &mut free);
    assert_eq!(free, BTreeSet::from(["i".into()]));
    let SyntaxProposition::And(left, right) = guard else {
        panic!("{guard:?}")
    };
    assert!(matches!(*left, SyntaxProposition::ForAll { .. }));
    assert!(diagnostics::describe_click_proposition(&right).contains("false"));
}

#[test]
fn consuming_projection_rejects_extra_permissions_and_cycles_in_premises() {
    for (source, expected) in [
        (
            "extern void cleanup(int32* item) { owns *item; }",
            "explicit contract",
        ),
        (
            "abstract resource Other(x:int32); extern void cleanup(int32 item) { consumes Other(item); }",
            "explicit contract",
        ),
        (
            "extern void cleanup(int32 item) { requires valid(item); }",
            "recursive",
        ),
        (
            "extern void cleanup(int32 item) { requires valid(item) == true; }",
            "recursive",
        ),
    ] {
        let error = bind(source, &[("valid", "cleanup")]).unwrap_err();
        assert!(error.message().contains(expected), "{error}");
    }
    // Postconditions do not participate in composing requirements.
    let table = bind(
        "extern void cleanup(int32 item) { ensures valid(item); }",
        &[("valid", "cleanup")],
    )
    .unwrap();
    assert!(table["valid"].body.is_none());
}
