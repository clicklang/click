//! Exclude one constant from one explicit non-strict Integer bound.
use super::arithmetic_special::ArithmeticRuleError as Error;
use crate::kernel::{IntegerComparisonOperator as Op, Proposition};

pub(super) fn check(
    node: usize,
    bounds: &[usize],
    premises: &[Proposition],
    result: &Proposition,
) -> Result<(), Error> {
    let invalid = || Error::InvalidIntegerBoundExclusion(node);
    if crate::instrumentation::deadline_exceeded_with_work(5) {
        return Err(Error::WorkLimitExceeded);
    }
    if bounds.len() != 1 {
        return Err(invalid());
    }
    let Some((Op::NotEqual, [a, b], true) | (Op::Equal, [a, b], false)) =
        result.written_integer_comparison()
    else {
        return Err(invalid());
    };
    let (term, excluded) = if let Some(c) = a.as_const() {
        (&b, c)
    } else if let Some(c) = b.as_const() {
        (&a, c)
    } else {
        return Err(invalid());
    };
    let Some((Op::LessEqual, [lo, hi], true)) = (premises
        .get(bounds[0])
        .ok_or(Error::InvalidPremise(bounds[0]))?)
    .written_integer_comparison() else {
        return Err(invalid());
    };
    let (endpoint, lower) = if &hi == term {
        (lo.as_const(), true)
    } else if &lo == term {
        (hi.as_const(), false)
    } else {
        return Err(invalid());
    };
    let endpoint = endpoint.ok_or_else(invalid)?;
    let work = usize::try_from(endpoint.bits())
        .unwrap_or(usize::MAX)
        .saturating_add(usize::try_from(excluded.bits()).unwrap_or(usize::MAX))
        .saturating_add(16);
    if crate::instrumentation::deadline_exceeded_with_work(work) {
        return Err(Error::WorkLimitExceeded);
    }
    if if lower {
        excluded < endpoint
    } else {
        excluded > endpoint
    } {
        Ok(())
    } else {
        Err(invalid())
    }
}
