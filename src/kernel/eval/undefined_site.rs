//! Where in a refused statement its undefined behavior arises.
//!
//! A statement transition reports undefined behavior by kind only. When a
//! step is refused for it, the diagnostic names the operation as well: the
//! statement's expressions are evaluated again at its entry state, innermost
//! first, and the first one whose own evaluation has a path with the same
//! kind is the site. This runs only to word a refusal, never while checking.

use super::*;

/// The part of a statement whose evaluation has the reported undefined
/// behavior.
#[derive(Clone, Debug)]
pub enum UndefinedBehaviorSite {
    /// An expression the statement evaluates.
    Expression(ProgramExpression),
    /// The store through this pointer expression, when no operand of the
    /// store has the behavior itself.
    Store(ProgramExpression),
}

/// The innermost operation of `statement` that has `kind` at `state`, or
/// `None` when no single operation can be named.
///
/// The search never descends into an operand that a guard decides whether
/// to evaluate (the right side of `&&` and `||`, the arms of `?:`), nor
/// into the place an `&` names, so it never blames an operation the
/// statement does not run. Such an operand is reported through the
/// expression that contains it.
pub fn locate_undefined_behavior(
    state: &ExecutionState,
    statement: &ProgramStatement,
    assumptions: &PureFactContext,
    kind: &UndefinedBehavior,
) -> Option<UndefinedBehaviorSite> {
    let mut expressions = Vec::new();
    statement_expressions(statement, &mut expressions);
    for (expression, condition) in expressions {
        if let Some(site) = innermost_site(state, expression, condition, assumptions, kind) {
            return Some(UndefinedBehaviorSite::Expression(site.clone()));
        }
    }
    match statement {
        ProgramStatement::Store { pointer, .. } | ProgramStatement::TypedStore { pointer, .. } => {
            Some(UndefinedBehaviorSite::Store(pointer.clone()))
        }
        _ => None,
    }
}

/// [`locate_undefined_behavior`] for a controlling expression evaluated on
/// its own, as a branch or loop condition is.
pub fn locate_undefined_behavior_in_condition(
    state: &ExecutionState,
    condition: &ProgramExpression,
    assumptions: &PureFactContext,
    kind: &UndefinedBehavior,
) -> Option<UndefinedBehaviorSite> {
    innermost_site(state, condition, true, assumptions, kind)
        .map(|site| UndefinedBehaviorSite::Expression(site.clone()))
}

/// The first pointer operand of `site`, or `site` itself, whose value at `state`
/// is into a freed allocation, with that value and the allocation's base. Like
/// the rest of this file, it runs only to word a refusal.
pub fn locate_freed_pointer<'a>(
    state: &ExecutionState,
    site: &'a ProgramExpression,
    assumptions: &PureFactContext,
) -> Option<(&'a ProgramExpression, Address, Address)> {
    let mut candidates = Vec::new();
    unconditional_operands(site, &mut candidates);
    candidates.push(site);
    candidates.into_iter().find_map(|operand| {
        let mut budget = ExecutionBudget::beside_live_state();
        let paths = evaluate_expression_value_paths(state, operand, assumptions, &mut budget);
        paths.ok()?.into_iter().find_map(|path| {
            let ExpressionOutcome::Value(value) = path.outcome else {
                return None;
            };
            let address = value.pointer()?.address().clone();
            let block = freed_allocation_at(state, &address, assumptions)?;
            Some((operand, address, block))
        })
    })
}

/// The owned resource at `state` that has a field known to hold `address`, and
/// that field's name.
pub fn owned_field_holding<'a>(
    state: &'a ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<(&'a crate::kernel::ResourceInstance, &'a str)> {
    let owned = state
        .resources()
        .facts()
        .iter()
        .filter(|fact| fact.is_own());
    let instances = owned.filter_map(|fact| match fact.resource() {
        Resource::Instance(instance) => Some(instance),
        _ => None,
    });
    instances.into_iter().find_map(|instance| {
        let fields = instance.schema().fields().iter().enumerate();
        fields.into_iter().find_map(|(index, (name, _))| {
            let Some(crate::kernel::ResourceFieldValue::Program(value)) =
                instance.fields().get(index)
            else {
                return None;
            };
            let held = value.pointer()?.address();
            let same = assumptions.addresses_known_equal(held, address);
            same.then_some((instance, name.as_str()))
        })
    })
}

/// The expressions `statement` evaluates itself, each with whether its value
/// is tested for truth. Nested statement bodies are not stepped with it.
pub(super) fn statement_expressions<'a>(
    statement: &'a ProgramStatement,
    expressions: &mut Vec<(&'a ProgramExpression, bool)>,
) {
    match statement {
        ProgramStatement::Declare {
            initializer,
            zero_fill,
            ..
        } => {
            for expression in initializer
                .iter()
                .chain(zero_fill.iter().flat_map(ZeroFill::expressions))
            {
                expressions.push((expression, false));
            }
        }
        ProgramStatement::Assign { expression, .. }
        | ProgramStatement::HeapAllocate {
            bytes: expression, ..
        }
        | ProgramStatement::HeapFree {
            pointer: expression,
        }
        | ProgramStatement::Return(expression)
        | ProgramStatement::Throw(expression)
        | ProgramStatement::Switch { expression, .. }
        | ProgramStatement::StepValue { expression, .. } => expressions.push((expression, false)),
        ProgramStatement::Assert { condition, .. }
        | ProgramStatement::LoopTest { condition, .. }
        | ProgramStatement::If { condition, .. } => expressions.push((condition, true)),
        ProgramStatement::Loop { test, .. } => {
            if let Some(condition) = test.source_condition() {
                expressions.push((condition, true));
            }
        }
        ProgramStatement::CreateClosure {
            captures: arguments,
            ..
        }
        | ProgramStatement::CallConstruct { arguments, .. } => {
            expressions.extend(arguments.iter().map(|argument| (argument, false)));
        }
        ProgramStatement::Call {
            arguments, callee, ..
        }
        | ProgramStatement::CallResult {
            arguments, callee, ..
        } => {
            expressions.extend(callee.iter().map(|callee| (&callee.pointer, false)));
            expressions.extend(arguments.iter().map(|argument| (argument, false)));
        }
        ProgramStatement::Store { pointer, value }
        | ProgramStatement::TypedStore { pointer, value, .. } => {
            expressions.push((pointer, false));
            expressions.push((value, false));
        }
        ProgramStatement::AssertSeparate {
            left: target,
            right: source,
            ..
        }
        | ProgramStatement::CopyAggregate { target, source, .. }
        | ProgramStatement::InitializeScalarArray { target, source, .. } => {
            expressions.push((target, false));
            expressions.push((source, false));
        }
        ProgramStatement::Update { operand, .. } => expressions.push((operand, false)),

        ProgramStatement::Seq(statements) => statement_expressions(statements.first(), expressions),
        ProgramStatement::ThrowOpaque(_)
        | ProgramStatement::BuiltinConstantP { .. }
        | ProgramStatement::Skip
        | ProgramStatement::DeclareStatic { .. }
        | ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::DeclareAggregate { .. }
        | ProgramStatement::TryCatchInt32 { .. }
        | ProgramStatement::UnwindCleanup { .. }
        | ProgramStatement::EndAutomaticLifetimes { .. } => {}
    }
}

fn innermost_site<'a>(
    state: &ExecutionState,
    expression: &'a ProgramExpression,
    condition: bool,
    assumptions: &PureFactContext,
    kind: &UndefinedBehavior,
) -> Option<&'a ProgramExpression> {
    let mut children = Vec::new();
    unconditional_operands(expression, &mut children);
    for child in children {
        if let Some(site) = innermost_site(state, child, false, assumptions, kind) {
            return Some(site);
        }
    }
    has_undefined_behavior(state, expression, condition, assumptions, kind).then_some(expression)
}

fn has_undefined_behavior(
    state: &ExecutionState,
    expression: &ProgramExpression,
    condition: bool,
    assumptions: &PureFactContext,
    kind: &UndefinedBehavior,
) -> bool {
    let mut budget = ExecutionBudget::beside_live_state();
    let paths = if condition {
        evaluate_retained_condition_paths(state, expression, assumptions, &mut budget)
    } else {
        evaluate_expression_value_paths(state, expression, assumptions, &mut budget)
    };
    paths.is_ok_and(|paths| {
        paths.iter().any(|path| {
            matches!(&path.outcome, ExpressionOutcome::UndefinedBehavior(found)
                if std::mem::discriminant(found) == std::mem::discriminant(kind))
        })
    })
}

/// The operands of `expression` that are evaluated whenever it is.
fn unconditional_operands<'a>(
    expression: &'a ProgramExpression,
    operands: &mut Vec<&'a ProgramExpression>,
) {
    match expression {
        ProgramExpression::Ternary { condition, .. } => operands.push(condition),
        ProgramExpression::And(left, _) | ProgramExpression::Or(left, _) => operands.push(left),
        ProgramExpression::AddressOf(place) | ProgramExpression::CheckedObjectAddress(_, place) => {
            place_address_operands(place, operands);
        }
        _ => crate::kernel::program_expression::for_each_child(expression, |child| {
            operands.push(child);
        }),
    }
}

/// The operands evaluated to form the address of `place` without reading
/// it: the pointer of `*p`, and the base and index of `a[i]`.
fn place_address_operands<'a>(
    place: &'a ProgramExpression,
    operands: &mut Vec<&'a ProgramExpression>,
) {
    match place {
        ProgramExpression::Load(pointer) | ProgramExpression::TypedLoad { pointer, .. } => {
            operands.push(pointer);
        }
        ProgramExpression::Index(base, index) => {
            operands.push(base);
            operands.push(index);
        }
        _ => {}
    }
}
