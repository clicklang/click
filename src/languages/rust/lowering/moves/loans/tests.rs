use super::*;
use crate::languages::rust::{charon, names, schema::Span};
use returned_loans::Origin;

pub(super) fn vector_method(method: &str, result: Type) -> Function {
    let mut name = names::qualified_name(method.split("::"));
    names::push_type_argument(&mut name, "u32");
    let receiver = Type::Reference {
        mutable: true,
        pointee: Box::new(Type::Collection {
            constructor: "Vec".into(),
            element: Box::new(Type::U32),
        }),
    };
    charon::core_declaration(
        &name,
        result,
        [("v", receiver), ("i", Type::Usize)],
        method.into(),
        Span { line: 1, column: 1 },
    )
}

fn half() -> Type {
    Type::Borrowed {
        constructor: "SliceMut".into(),
        element: Box::new(Type::U32),
    }
}

pub(super) fn split_method() -> Function {
    vector_method(
        "Vec::split_at_mut",
        Type::Tuple {
            components: vec![half(), half()],
        },
    )
}

fn bind<'a>(result: &'a LoanResult<Origin<'_>>, callee: &'a Function) -> Loan<'a> {
    let mut steps = 1..;
    Loan::bind(0, 0, callee, result, || steps.next().unwrap()).unwrap()
}

#[test]
fn sibling_halves_have_one_expiry_for_the_whole_tuple() {
    let method = split_method();
    let origin = Origin::library(&method).unwrap();
    let expiry = origin.loan.expiry.name().to_owned();
    let plan = LoanResult::Whole(origin);
    let loan = bind(&plan, &method);
    assert_eq!(
        loan.captures[1], None,
        "the midpoint is private to the split"
    );
    let saved = |i: usize| operand(loan.captures[i].unwrap());
    assert_eq!(
        loan.finish(),
        program_call(
            expiry,
            vec![saved(0), operand(loan.slot), operand(loan.snapshots[0].1)]
        )
    );
    assert_eq!(loan.backing(Some(0)), loan.backing(Some(1)));
}

/// Simulate mixed(a, n, b) returning (left, n, right), with indices
/// n and n+1. Only the second expiry consumes n and the whole tuple.
#[test]
fn projected_expiries_and_contracts_select_the_same_backings() {
    let item = Type::Reference {
        mutable: true,
        pointee: Box::new(Type::U32),
    };
    let method = vector_method("Vec::index_mut", item.clone());
    let left = Origin::library(&method).unwrap();
    let mut right = left.clone();
    right.loan.receiver = 2;
    right.loan.arguments = vec![
        LoanInput::binary(
            LoanOperator::Add,
            LoanInput::Parameter(1),
            LoanInput::Usize(1),
        )
        .unwrap(),
    ];
    let mut left = left;
    for (index, origin) in [(0, &mut left), (2, &mut right)] {
        origin.loan.projection = LoanProjection::Path(LoanPath::field(3, index));
    }
    let plan = LoanResult::Fields(vec![left, right]);
    let contract = plan.clone().map(|origin| origin.loan);
    let mut wrapper = method.clone();
    wrapper.parameters.push(method.parameters[0].clone());
    wrapper.return_type = Type::Tuple {
        components: vec![item.clone(), Type::Usize, item],
    };
    let loan = bind(&plan, &wrapper);
    let saved = |i: usize| operand(loan.captures[i].unwrap());
    let mut calls = Vec::new();
    for (position, binding) in contract.contract_bindings().enumerate() {
        let index = binding.projection.first_field().expect("a projected loan");
        assert_eq!(index, [0, 2][position]);
        assert_eq!(binding.receiver, index);
        let (_, root) = loan.backing(Some(index)).unwrap();
        assert_eq!(operand(root), saved(binding.receiver));
        let (receiver, before) = loan.snapshots[position];
        assert_eq!(receiver, binding.receiver);
        let (offset, pair) = if index == 0 {
            (
                observe_operand(saved(1)),
                observe_operand(operand(loan.slot)),
            )
        } else {
            (
                rust_scalar_cast(
                    crate::kernel::program_expression::add(
                        saved(1),
                        crate::kernel::program_expression::uint64_literal(1),
                    ),
                    ProgramType::UInt64,
                ),
                operand(loan.slot),
            )
        };
        let slot = ProgramExpression::EnumField {
            value: Box::new(pair),
            variant: crate::program_types::tuples::type_name(3),
            index,
        };
        calls.push(program_call(
            binding.expiry.name(),
            vec![operand(root), offset, slot, operand(before)],
        ));
    }
    assert!(loan.backing(None).is_err());
    assert!(loan.backing(Some(1)).is_err());
    assert_eq!(
        loan.finish(),
        calls.into_iter().reduce(program_seq).unwrap()
    );
}

#[test]
fn a_guard_shares_the_snapshot_but_each_path_releases_its_operands() {
    let get = vector_method(
        "Vec::get_mut",
        Type::Enum {
            name: names::option_type_name("&mut u32"),
        },
    );
    let yes = Origin::library(&get).unwrap();
    let mut no = yes.clone();
    no.loan.arguments[0] = LoanInput::Parameter(3);
    let plan = LoanResult::Choice {
        guard: 2,
        arms: [yes, no],
    };
    let contract = plan.clone().map(|origin| origin.loan);
    assert_eq!(contract.contract_bindings().count(), 1);
    let mut wrapper = get.clone();
    let mut guard = get.parameters[1].clone();
    guard.value_type = Type::Bool;
    wrapper
        .parameters
        .extend([guard, get.parameters[1].clone()]);
    let loan = bind(&plan, &wrapper);
    assert_eq!(loan.snapshots.len(), 1);
    let saved = |i: usize| operand(loan.captures[i].unwrap());
    let expiry = crate::languages::rust::standard_library::on_expiry(&get).unwrap();
    let call = |i| {
        program_call(
            &expiry,
            vec![
                saved(0),
                saved(i),
                operand(loan.slot),
                operand(loan.snapshots[0].1),
            ],
        )
    };
    assert_eq!(loan.finish(), program_if(saved(2), call(1), call(3)));
}
