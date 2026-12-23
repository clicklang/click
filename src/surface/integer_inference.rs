//! Integer type decisions shared by bindings, generic calls and observations.
//! The caller resolves names in its lexical scope. No proof facts, evaluation
//! or expected result of a call participate in the choice.

use super::*;

pub(super) enum Context<'a> {
    /// An initializer without a declared type. Machine arithmetic needs a choice.
    Binding,
    /// A parameter may leave a numeral for another occurrence of the same T.
    Argument(&'a ClickType),
    /// Synthesize a type for a standalone value, including type_of and pack.
    Value,
    /// Leave literal-only constructor fields available for contextual typing.
    Constructor,
}

pub(super) fn is_bare_numeral(term: &SyntaxTerm) -> bool {
    matches!(term, SyntaxTerm::IntegerLiteral(_))
        || matches!(term, SyntaxTerm::Negate(inner) if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)))
}

/// Only a direct occurrence of T can defer a bare numeral. A suffix, cast
/// or explicit calculation supplies its own type.
pub(super) fn deferred_numeral<'a>(expected: &'a ClickType, term: &SyntaxTerm) -> Option<&'a str> {
    match expected {
        ClickType::Parameter(binder) if is_bare_numeral(term) => Some(binder),
        _ => None,
    }
}

pub(super) fn numeral_default(expression: &SyntaxTerm) -> Option<ClickType> {
    // A negative numeral has the default width of its magnitude after
    // the int32 minimum. Keep the same default as native lowering.
    if let SyntaxTerm::Negate(inner) = expression
        && let SyntaxTerm::IntegerLiteral(text) = inner.as_ref()
        && text.parse::<u64>().is_ok_and(|n| n > i32::MAX as u64 + 1)
    {
        return numeral_default(inner);
    }
    let ProgramExpression::Value(value) = contract_expression_as_program_expression(expression)?
    else {
        return None;
    };
    Some(generics::click_type_from_stored_value(value.retained()))
}

pub(super) fn is_literal_expression(expression: &SyntaxTerm) -> bool {
    literals_only(expression, false)
}

/// A state selection around a numeral is transparent when comparing
/// lowered operands or inferring a match result from its other arms.
pub(super) fn literal_across_states(expression: &SyntaxTerm) -> bool {
    literals_only(expression, true)
}

/// Whether `expression` is an unsuffixed literal above the `int64` maximum,
/// negated or not, looking through a change of observation point.
pub(super) fn is_wide_literal(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::IntegerLiteral(text) => text.parse::<i64>().is_err(),
        SyntaxTerm::Negate(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => is_wide_literal(inner),
        _ => false,
    }
}

fn literals_only(expression: &SyntaxTerm, through_states: bool) -> bool {
    match expression {
        SyntaxTerm::IntegerLiteral(_) => true,
        SyntaxTerm::Negate(inner) => literals_only(inner, through_states),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } if through_states => literals_only(inner, through_states),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            literals_only(left, through_states) && literals_only(right, through_states)
        }
        _ => false,
    }
}

/// Decide what the position fixes before asking the caller for a type.
/// Argument validation still checks the whole operand, even inside casts.
/// For standalone arithmetic only the leaves need lexical resolution.
pub(super) fn infer<E>(
    expression: &SyntaxTerm,
    context: Context<'_>,
    resolve: &dyn Fn(&SyntaxTerm) -> Result<Option<ClickType>, E>,
) -> Result<Option<ClickType>, E> {
    use validation::arithmetic_result_type;
    crate::instrumentation::record_deterministic_work(1);
    if let Context::Argument(expected) = context {
        return if deferred_numeral(expected, expression).is_some() {
            Ok(None)
        } else if is_bare_numeral(expression) {
            Ok(numeral_default(expression))
        } else {
            resolve(expression)
        };
    }
    match expression {
        SyntaxTerm::MachineContext(ty, _) => return Ok(Some(ClickType::Program(*ty))),
        SyntaxTerm::IntegerContext(_) => return Ok(Some(ClickType::Integer)),
        _ => {}
    }
    match context {
        Context::Binding => {
            // Keep the existing distinction between a literal and a calculation.
            if !is_bare_numeral(expression) && is_literal_expression(expression) {
                return Ok(Some(ClickType::Integer));
            }
            return resolve(expression);
        }
        Context::Constructor if is_literal_expression(expression) => return Ok(None),
        _ => {}
    }
    let (left, right) = match expression {
        SyntaxTerm::IntegerLiteral(_) => return Ok(numeral_default(expression)),
        SyntaxTerm::Call { name, .. }
            if name == "to_integer" || integer_truncation::is_integer_truncation(name) =>
        {
            return Ok(Some(ClickType::Integer));
        }
        SyntaxTerm::Call { name, .. }
            if let Some(ty) = integer_conversions::integer_conversion_target(name) =>
        {
            return Ok(Some(ClickType::Program(ty)));
        }
        SyntaxTerm::Negate(inner) | SyntaxTerm::BitwiseNot(inner) => {
            // Keep the signed minimum together with its sign.
            if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_))
                && let Some(ty) = numeral_default(expression)
            {
                return Ok(Some(ty));
            }
            return Ok(match infer(inner, Context::Value, resolve)? {
                Some(ClickType::Integer) => Some(ClickType::Integer),
                Some(ClickType::Program(ty)) => {
                    arithmetic_result_type(Some(ty), Some(ty)).map(ClickType::Program)
                }
                _ => None,
            });
        }
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right)
        | SyntaxTerm::Divide(left, right)
        | SyntaxTerm::Remainder(left, right)
        | SyntaxTerm::BitwiseAnd(left, right)
        | SyntaxTerm::BitwiseOr(left, right)
        | SyntaxTerm::BitwiseXor(left, right)
        | SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::RustShiftLeft(left, right)
        | SyntaxTerm::RustShiftRight(left, right)
        | SyntaxTerm::If {
            then_branch: left,
            else_branch: right,
            ..
        } => (left, right),
        _ => return resolve(expression),
    };
    let a = infer(left, Context::Value, resolve)?;
    let b = infer(right, Context::Value, resolve)?;
    Ok(match (a, b) {
        (a, b) if matches!(expression, SyntaxTerm::If { .. }) && a == b => a,
        (Some(ClickType::Integer), Some(ClickType::Integer)) => Some(ClickType::Integer),
        (Some(ClickType::Integer), _) if is_literal_expression(right) => Some(ClickType::Integer),
        (_, Some(ClickType::Integer)) if is_literal_expression(left) => Some(ClickType::Integer),
        (Some(ClickType::Program(a)), Some(ClickType::Program(b))) => {
            validation::binary_result_type(expression, Some(a), Some(b)).map(ClickType::Program)
        }
        _ => None,
    })
}
