//! Validate the four cited endpoints and charge work before exact arithmetic.
use super::arithmetic_special::ArithmeticRuleError as Error;
use crate::kernel::{IntegerComparisonOperator, IntegerTerm, Proposition, SharedIntegerTerm};
use num_bigint::BigInt;

/// The two sides of an Integer `<=` fact.
pub(super) fn order(proposition: &Proposition) -> Option<[SharedIntegerTerm; 2]> {
    let (IntegerComparisonOperator::LessEqual, operands, true) =
        proposition.written_integer_comparison()?
    else {
        return None;
    };
    Some(operands)
}

#[derive(Clone, Copy)]
pub(super) enum Rule {
    Product,
    Division,
}

pub(super) fn check(
    rule: Rule,
    node: usize,
    bounds: &[usize],
    premises: &[Proposition],
    result: &Proposition,
) -> Result<(), Error> {
    let invalid = || match rule {
        Rule::Product => Error::InvalidIntegerProductBounds(node),
        Rule::Division => Error::InvalidIntegerDivisionBounds(node),
    };
    if crate::instrumentation::deadline_exceeded_with_work(5) {
        return Err(Error::WorkLimitExceeded);
    }
    if bounds.len() != 4 {
        return Err(invalid());
    }
    let goal = order(result).ok_or(Error::InvalidOperator(node))?;
    let [goal_left, goal_right] = &goal;
    let (expression, target, lower) = if let Some(target) = goal_left.as_const() {
        (goal_right, target, true)
    } else if let Some(target) = goal_right.as_const() {
        (goal_left, target, false)
    } else {
        return Err(Error::InvalidOperator(node));
    };
    let (left, right, remainder) = match (rule, expression.as_ref()) {
        (Rule::Product, IntegerTerm::Multiply(a, b))
        | (Rule::Division, IntegerTerm::TruncatingQuotient(a, b)) => (a, b, false),
        (Rule::Division, IntegerTerm::TruncatingRemainder(a, b)) => (a, b, true),
        _ => return Err(Error::InvalidOperator(node)),
    };
    let endpoint = |position: usize| {
        let index = &bounds[position];
        let premise = premises.get(*index).ok_or(Error::InvalidPremise(*index))?;
        let [first, second] = order(premise).ok_or_else(invalid)?;
        let operand = if position < 2 { left } else { right };
        // A bound may name the operand or any observation with its value
        // reading (rule W): a narrow operand of a product is read through its
        // promotion, which `to_integer(a)` as written does not name.
        let names = |bounded: &SharedIntegerTerm| {
            bounded == operand
                || (matches!(rule, Rule::Product) && bounded.value_read() == operand.value_read())
        };
        let endpoint = if position.is_multiple_of(2) && names(&second) {
            first
        } else if position % 2 == 1 && names(&first) {
            second
        } else {
            return Err(invalid());
        };
        if endpoint.as_const().is_none() {
            return Err(invalid());
        }
        Ok(endpoint)
    };
    let terms = [endpoint(0)?, endpoint(1)?, endpoint(2)?, endpoint(3)?];
    let endpoints = terms
        .each_ref()
        .map(|term| term.as_const().expect("checked constant endpoint"));
    let bits = |value: &BigInt| {
        usize::try_from(value.bits())
            .unwrap_or(usize::MAX)
            .saturating_add(1)
    };
    // Charge magnitude-dependent arithmetic and comparisons before doing
    // any BigInt arithmetic. No source-expression subtree needs to be walked:
    // the four operand identities are shared Integer DAG node identities.
    let mut work = bits(target);
    for a in &endpoints[..2] {
        for b in &endpoints[2..] {
            work =
                work.saturating_add(bits(a).saturating_mul(bits(b)))
                    .saturating_add(8usize.saturating_mul(
                        bits(a).saturating_add(bits(b)).saturating_add(bits(target)),
                    ));
        }
    }
    if crate::instrumentation::deadline_exceeded_with_work(work) {
        return Err(Error::WorkLimitExceeded);
    }
    if endpoints[0] > endpoints[1] || endpoints[2] > endpoints[3] {
        return Err(invalid());
    }
    match rule {
        Rule::Product => {
            super::integer_product_bounds::check_products(node, endpoints, target, lower)
        }
        Rule::Division => super::integer_division_bounds::check_division(
            node, endpoints, target, lower, remainder,
        ),
    }
}
