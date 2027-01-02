use super::*;

fn declarations(params: &str, result: &str, body: &str) -> Result<LoanDeclarations, ClickError> {
    ClickProject::new(
        "caller.click",
        [
            ClickModuleSource::new(
                "api.interface.click",
                format!("fn helper<T>({params}) -> {result} {{ {body} }}"),
                [],
            ),
            ClickModuleSource::new(
                "caller.click",
                "verifying \"slots.rs\";",
                ["api.interface.click".into()],
            ),
        ],
    )
    .rust_loan_declarations()
}

#[test]
fn shared_view_binds_the_owner_without_an_index_or_value_claim() {
    let loans = declarations(
        "xs: &VecDeque<Option<Box<T>>>, ys: &VecDeque<Option<Box<T>>>",
        "&Option<Box<T>>",
        "views *ys; views VecDeque<Option<Box<T>>>(*ys) as input;
         projects element_view<VecDeque<Option<Box<T>>>, Option<Box<T>>>(result, old(*ys)) from input;",
    )
    .unwrap();
    let Some(LoanResult::Whole(opening)) = &loans["helper"] else {
        panic!("one borrow")
    };
    assert_eq!(opening.target, LoanTarget::Result);
    assert_eq!(
        opening.call,
        LoanCall {
            operation: "VecDeque::index".into(),
            inputs: vec![LoanInput::Parameter(1)]
        }
    );
}

#[test]
fn observer_calls_and_their_model_projections_bind_the_same_entry_value() {
    let observer = LoanObserver::named("VecDeque::len").unwrap();
    for index in [
        "old(q.len())",
        "deque::count(old(*q))",
        "click::rust::deque::count(old(*q))",
        "old(deque::count(*q))",
    ] {
        let loans = declarations(
            "v: &mut Vec<T>, q: &VecDeque<T>",
            "&mut T",
            &format!(
                "owns *v; consumes Vec<T>(*v);
                 produces element_loan<Vec<T>,T>(v,{index},result,old(*v));"
            ),
        )
        .unwrap();
        let Some(LoanResult::Whole(opening)) = &loans["helper"] else {
            panic!("one indexed borrow")
        };
        assert_eq!(
            opening.call.inputs,
            [
                LoanInput::Parameter(0),
                LoanInput::Observed {
                    receiver: 1,
                    observer
                }
            ],
            "{index}"
        );
    }
}

#[test]
fn match_expiry_inputs_by_position_and_reverse_a_negative_guard() {
    let loans = declarations(
        "xs: &mut Vec<T>, i: usize, j: usize, left: bool",
        "Option<&mut T>",
        "owns *xs; consumes Vec<T>(*xs);
        produces optional_loan<T>(xs, if left == false { j } else { i }, old(*xs));
        produces write_item<T>(result);",
    )
    .unwrap();
    let Some(LoanResult::Choice { guard, arms }) = &loans["helper"] else {
        panic!("conditional index")
    };
    assert_eq!(*guard, 3);
    for (i, arm) in arms.iter().enumerate() {
        assert_eq!(arm.call.operation, "Vec::get_mut");
        assert_eq!(
            arm.call.inputs,
            [LoanInput::Parameter(0), LoanInput::Parameter(i + 1)]
        );
    }
}

#[test]
fn bind_each_split_component_once_by_position() {
    let openings=declarations("v: &mut Vec<T>, i: usize", "(&mut T, &mut [T])",
        "owns *v; consumes Vec<T>(*v);
         produces part<T>(v, result.1);
         produces part_loan<T>(v, vec::partition_mut(old(*v),i,0u64), old(v.len()) - 2usize * i, result.0);
         produces *result.0; produces T(*result.0);").unwrap();
    let Some(LoanResult::Fields(fields)) = &openings["helper"] else {
        panic!("fields")
    };
    assert_eq!(
        fields[0].call,
        LoanCall {
            operation: "Vec::split_at_mut".into(),
            inputs: vec![LoanInput::Parameter(0), LoanInput::Parameter(1)]
        }
    );
    let LoanTarget::Product(parts) = &fields[0].target else {
        panic!("product")
    };
    assert_eq!(
        parts[1],
        LoanComponent {
            field: 1,
            child: None
        }
    );
    assert_eq!(parts[0].field, 0);
    let child = parts[0].child.as_ref().unwrap();
    assert_eq!(child.operation, "SliceMut::index_mut");
    let [LoanInput::Computed(index)] = &child.inputs[..] else {
        panic!("one index")
    };
    assert_eq!(index.operator, LoanOperator::Subtract);
    assert!(matches!(
        index.left,
        LoanInput::Observed { receiver: 0, .. }
    ));
    let LoanInput::Computed(offset) = &index.right else {
        panic!("offset")
    };
    assert_eq!(offset.operator, LoanOperator::Multiply);
    assert_eq!(offset.left, LoanInput::Usize(2));
    assert_eq!(offset.right, LoanInput::Parameter(1));
}

#[test]
fn a_value_claim_cannot_supply_missing_or_ambiguous_permissions() {
    let parse = |clauses: &str| {
        declarations(
            "a: &mut Vec<T>, b: &mut Vec<T>, i: usize",
            "&mut T",
            &format!(
                "owns *a; owns *b; consumes Vec<T>(*a); consumes Vec<T>(*b);
        ensures *result == old(a[i]); {clauses}"
            ),
        )
    };
    assert!(parse("").unwrap()["helper"].is_none());
    for (clause, message) in [
        ("produces range_write<T>();", "ambiguous owner"),
        (
            "produces element_loan<Vec<T>,T>(a,i,result,old(*b));",
            "different owners",
        ),
        (
            "produces element_loan<Vec<T>,T>(a,i,result,*a);",
            "entry value",
        ),
        (
            "produces element_loan<Vec<T>,T>(a,j,result,old(*a));",
            "unknown returned borrow parameter",
        ),
        (
            "produces element_loan<Vec<T>,T>(a,b.len(),result,old(*a));",
            "at entry",
        ),
        (
            "produces element_loan<Vec<T>,T>(a,vec::len(*b),result,old(*a));",
            "entry value",
        ),
        (
            "produces element_loan<Vec<T>,T>(a,other::len(old(*b)),result,old(*a));",
            "unknown returned borrow observer",
        ),
        (
            "projects element_view<Vec<T>,T>(result,old(*a)) from missing;",
            "missing input view",
        ),
        (
            "projects element_view<Vec<T>,T>(result,old(*a));",
            "name its input view",
        ),
        ("produces part<T>(a,result.1);", "no matching expiry"),
        (
            "produces part_loan<T>(a,vec::partition_mut(old(*a),i,0u64),i,result.1);
         produces part_loan<T>(a,vec::partition_mut(old(*a),i,0u64),i,result.0);",
            "repeated returned child",
        ),
    ] {
        let error = parse(clause).expect_err(clause).report();
        assert!(error.contains(message), "{clause}: {error}");
    }
}
