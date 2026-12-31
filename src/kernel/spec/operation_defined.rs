//! The `defined(...)` special form: the domain of an expression's root
//! operation, with its operands taken as values.
//!
//! Each operand is evaluated once, as an ordinary term. Its obligations stay
//! obligations of the lowered proposition, exactly as `ensures r == a + b`
//! owes `a + b`'s domain without claiming it. Its value is bound to a fresh
//! generated name, and the root is evaluated over those names, from no facts
//! and with C's evaluation rules. What that evaluation owes or selects is the
//! claim. A bound name reads its value and owes nothing, so the claim is the
//! root operation's own domain, the same kernel conditions the whole
//! expression's evaluation owes for that operation.
//!
//! `let` and loop entry are transparent, and a `let` whose body is its own
//! name is its value's operation. A conversion to its operand's own
//! type is transparent; any other conversion is the operation. `if` claims
//! its selected branch's domain under its condition, as `and`, `or` and
//! `implies` read their right sides. A form with no operand expressions is
//! evaluated whole.

use super::*;

struct DefinedPath {
    claim: Proposition,
    /// The value the root evaluation produced, when it produced one value.
    value: Option<SpecValue>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
}

// Keep this lowering's paths and operand states out of the recursive
// proposition lowerer's frame.
#[inline(never)]
pub(super) fn lower(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let unevaluated_before = budget.unevaluated_spec_paths;
    let paths = paths(scope, expression, assumptions, budget)?;
    // An operation the kernel could not evaluate is neither defined nor
    // undefined C. Lower no proposition, so lowering reports the error
    // instead of a definedness claim that is false.
    if budget.unevaluated_spec_paths != unevaluated_before {
        return Ok(Vec::new());
    }
    Ok(paths
        .into_iter()
        .map(|path| SpecPropositionPath {
            conjuncts: None,
            introductions: Vec::new(),
            proposition: path.claim,
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect())
}

fn paths(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<DefinedPath>> {
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        // An array member's decay retypes the member's address.
        SpecExpression::PointerCoercion(operand, _)
            if matches!(operand.as_ref(), SpecExpression::Subobject { .. }) =>
        {
            paths(scope, operand, assumptions, budget)
        }
        SpecExpression::Cast(operand, target)
        | SpecExpression::PointerCoercion(operand, target) => {
            conversion(scope, expression, operand, *target, assumptions, budget)
        }
        SpecExpression::LoopEntryState(inner) => {
            let Some(entry) = scope.loop_entry_state else {
                return Ok(Vec::new());
            };
            paths(
                SpecScope {
                    state: entry,
                    loop_entry_state: Some(entry),
                    values: None,
                    ..scope
                },
                inner,
                assumptions,
                budget,
            )
        }
        // A `let` whose body is its own name, possibly under conversions, as
        // a Click function or lambda application binds its result, is those
        // conversions of its value: its value's operation is the root.
        SpecExpression::Let { name, value, body }
            if let Some(result) = substitute_bound_result(name, value, body) =>
        {
            paths(scope, &result, assumptions, budget)
        }
        SpecExpression::Let { name, value, body } => {
            let mut result = Vec::new();
            for value_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                value,
                assumptions,
                budget,
            )? {
                let mut state = scope.state.clone();
                let mut values = scope.values.cloned().unwrap_or_default();
                bindings::bind_value(name, value_path.value, &mut state, &mut values);
                let context = assumptions_with_path_context(
                    assumptions,
                    &value_path.facts,
                    &value_path.obligations,
                );
                let body_scope = SpecScope {
                    state: &state,
                    values: Some(&values),
                    ..scope
                };
                for body_path in paths(body_scope, body, &context, budget)? {
                    let Some((facts, obligations)) =
                        merge_execution_pure_facts_and_obligations_under(
                            &value_path.facts,
                            &value_path.obligations,
                            &body_path.facts,
                            &body_path.obligations,
                            assumptions,
                            &context,
                        )
                    else {
                        continue;
                    };
                    result.push(DefinedPath {
                        facts,
                        obligations,
                        ..body_path
                    });
                }
            }
            Ok(result)
        }
        SpecExpression::If {
            condition,
            then_branch,
            else_branch,
        } => conditional(
            scope,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
        ),
        SpecExpression::AlgebraicMatch { scrutinee, arms } => {
            algebraic_match(scope, scrutinee, arms, assumptions, budget)
        }
        SpecExpression::ProgramExpression(fragment)
            if let Some((condition, then_branch, else_branch)) = fragment_conditional(fragment) =>
        {
            conditional(
                scope,
                &condition,
                &then_branch,
                &else_branch,
                assumptions,
                budget,
            )
        }
        _ => operation(scope, expression, assumptions, budget),
    }
}

/// A `match` claims its taken arm's root: the scrutinee is an operand,
/// evaluated once as an ordinary term, and each arm's body claims its own
/// root where its pattern matches, as `if` claims its taken branch's. The
/// claim is the conjunction, over the arms, of `forall bindings. scrutinee ==
/// Variant(bindings) implies claim`, with no quantifier for an arm without
/// bindings: the same guard the match's own evaluation puts on each arm's
/// obligations, so a premise and an obligation of one match agree.
fn algebraic_match(
    scope: SpecScope<'_>,
    scrutinee: &SpecAlgebraicExpression,
    arms: &[SpecAlgebraicMatchArm],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<DefinedPath>> {
    let selected =
        select_scalar_match_arms(&scrutinee.algebraic_type, arms).ok_or(ExecutionLimit::Paths)?;
    let mut result = Vec::new();
    for scrutinee_path in
        evaluate_spec_algebraic_at_state_with_bindings_in(scope, scrutinee, assumptions, budget)?
    {
        let context = assumptions_with_path_context(
            assumptions,
            &scrutinee_path.facts,
            &scrutinee_path.obligations,
        );
        let mut claims = Vec::with_capacity(arms.len());
        let mut truth = None;
        let mut obligations = Vec::new();
        let binder_level = budget.match_binder_level();
        for &(arm, schema) in &selected {
            budget.restore_match_binder_level(binder_level);
            let mut variables = Vec::with_capacity(schema.fields.len());
            let bindings =
                symbolic_algebraic_fields(scrutinee_path.value.algebraic_type(), schema, || {
                    let variable = budget.allocate_match_binder_variable()?;
                    variables.push(variable);
                    Ok(variable)
                })?;
            let mut body_scope = bindings::Scope::new(scope, arm.bindings.iter());
            for (binding, value) in arm.bindings.iter().zip(&bindings) {
                body_scope.bind_native_field(binding, value);
            }
            let mut arm_paths = paths(body_scope.as_scope(), &arm.body, &context, budget)?;
            // One claim per arm, as the match's evaluation takes one value
            // per arm. The arm's remaining facts mention its bindings and
            // stay in the arm.
            let Some(arm_path) = arm_paths.pop() else {
                return Err(ExecutionLimit::Paths);
            };
            if !arm_paths.is_empty() || arm_path.facts.has_path_conditions() {
                return Err(ExecutionLimit::Paths);
            }
            for obligation in arm_path.obligations {
                obligations.push(guard_scalar_match_obligation(
                    obligation,
                    &scrutinee_path.value,
                    arm,
                    &bindings,
                    &variables,
                    budget,
                )?);
            }
            if is_true(&arm_path.claim) {
                truth.get_or_insert(arm_path.claim);
                continue;
            }
            claims.push(guard_match_arm_proposition(
                arm_path.claim,
                &scrutinee_path.value,
                arm,
                &bindings,
                &variables,
                budget,
            )?);
        }
        // Every arm claiming nothing claims nothing, as an `if` whose
        // branches both do.
        let Some(claim) = claims
            .into_iter()
            .reduce(|left, right| Proposition::And(Box::new(left), Box::new(right)))
            .or(truth)
        else {
            return Err(ExecutionLimit::Paths);
        };
        result.push(DefinedPath {
            claim,
            value: None,
            facts: scrutinee_path.facts,
            obligations: {
                let mut all = scrutinee_path.obligations;
                all.extend(obligations);
                all
            },
        });
    }
    Ok(result)
}

/// A C `?:`, `&&` or `||` as the conditional it reads its operands under.
/// The condition, or the left side, is evaluated as an ordinary term; `?:`
/// claims its taken branch's root, and `&&` and `||` claim nothing of their
/// own: their right side is evaluated as an ordinary term only where the left
/// does not decide the result.
fn fragment_conditional(
    fragment: &ProgramExpression,
) -> Option<(SpecProposition, SpecExpression, SpecExpression)> {
    use crate::kernel::program_expression::int32_literal;
    let nonzero = |value: &ProgramExpression| SpecProposition::Comparison {
        left: SpecExpression::ProgramExpression(value.clone()),
        operator: ComparisonOperator::NotEqual,
        right: SpecExpression::ProgramExpression(int32_literal(0)),
    };
    // The right side evaluated as an ordinary term, owing its domain, under
    // a body that claims nothing.
    let truth = |value: &ProgramExpression| SpecExpression::Let {
        name: crate::kernel::GeneratedBinderId::fresh().binding_name(),
        value: Box::new(SpecExpression::ProgramExpression(value.clone())),
        body: Box::new(SpecExpression::ProgramExpression(int32_literal(1))),
    };
    match fragment {
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => Some((
            nonzero(condition),
            SpecExpression::ProgramExpression(then_branch.as_ref().clone()),
            SpecExpression::ProgramExpression(else_branch.as_ref().clone()),
        )),
        ProgramExpression::And(left, right) => Some((
            nonzero(left),
            truth(right),
            SpecExpression::ProgramExpression(int32_literal(0)),
        )),
        ProgramExpression::Or(left, right) => Some((
            nonzero(left),
            SpecExpression::ProgramExpression(int32_literal(1)),
            truth(right),
        )),
        _ => None,
    }
}

/// `body` with `value` in place of `name`, when `body` is `name` under
/// conversions only.
fn substitute_bound_result(
    name: &BindingName,
    value: &SpecExpression,
    body: &SpecExpression,
) -> Option<SpecExpression> {
    match body {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(bound)) if bound == name => {
            Some(value.clone())
        }
        SpecExpression::Cast(inner, target) => Some(SpecExpression::Cast(
            Box::new(substitute_bound_result(name, value, inner)?),
            *target,
        )),
        SpecExpression::PointerCoercion(inner, target) => Some(SpecExpression::PointerCoercion(
            Box::new(substitute_bound_result(name, value, inner)?),
            *target,
        )),
        _ => None,
    }
}

/// One operand of a root operation: a machine value, an Integer, an
/// algebraic value, or a value inside a C fragment.
#[derive(Clone, Copy)]
enum Operand<'a> {
    Value(&'a SpecExpression),
    Integer(&'a SpecIntegerExpression),
    Algebraic(&'a SpecAlgebraicExpression),
    Fragment(&'a ProgramExpression),
}

/// An expression of an operand's kind that reads its evaluated value.
#[derive(Clone)]
enum Reference {
    Value(SpecExpression),
    Integer(SpecIntegerExpression),
    Algebraic(SpecAlgebraicExpression),
    Fragment(ProgramExpression),
}

impl Reference {
    fn value(self) -> SpecExpression {
        match self {
            Self::Value(value) => value,
            _ => unreachable!("a machine operand"),
        }
    }
    fn integer(self) -> SpecIntegerExpression {
        match self {
            Self::Integer(value) => value,
            _ => unreachable!("an Integer operand"),
        }
    }
    fn algebraic(self) -> SpecAlgebraicExpression {
        match self {
            Self::Algebraic(value) => value,
            _ => unreachable!("an algebraic operand"),
        }
    }
    fn fragment(self) -> ProgramExpression {
        match self {
            Self::Fragment(value) => value,
            _ => unreachable!("a C fragment operand"),
        }
    }
}

/// The operands of a root operation, in evaluation order. A form without
/// operand expressions has none and is evaluated whole.
fn operands(expression: &SpecExpression) -> Vec<Operand<'_>> {
    use SpecExpression as E;
    match expression {
        crate::kernel::binary_spec_expression!(left, right) => {
            vec![Operand::Value(left), Operand::Value(right)]
        }
        E::Negate(operand) | E::BitwiseNot(operand) => vec![Operand::Value(operand)],
        // The format annotates the root operator itself.
        E::NarrowArithmetic(operator, _) => operands(operator),
        // Reached only where a conversion is the operation itself.
        E::Cast(operand, _) | E::PointerCoercion(operand, _) => vec![Operand::Value(operand)],
        E::MemoryLoad { pointer, .. } | E::Subobject { pointer, .. } => {
            vec![Operand::Value(pointer)]
        }
        E::PointerOffset {
            pointer, elements, ..
        } => vec![Operand::Value(pointer), Operand::Value(elements)],
        E::Requires { value, .. } => vec![Operand::Value(value)],
        E::SliceLength(slice) | E::SliceData(slice) => vec![Operand::Value(slice)],
        E::SliceFromRawParts { data, count } => vec![Operand::Value(data), Operand::Value(count)],
        E::IntegerToMachine { value, .. } => vec![Operand::Integer(value)],
        E::CountedResourceCount { arguments, .. } => {
            arguments.iter().flatten().map(Operand::Value).collect()
        }
        E::ObjectAddress(address) => vec![Operand::Value(&address.base)],
        // The fold's own domain includes every pass of its body; its bounds
        // and initial value are operands.
        E::RangeFold {
            start,
            end,
            initial,
            ..
        } => vec![
            Operand::Value(start),
            Operand::Value(end),
            Operand::Value(initial),
        ],
        // A by-value aggregate's field is a syntactic projection of the
        // parameter; its element indexes are the operands.
        E::AggregateFieldValue { pointer, .. } => {
            let mut indexes = Vec::new();
            projection_indexes(pointer, &mut indexes);
            indexes
        }
        E::PureFunctionApplication { call, .. } => {
            let arguments = call.arguments();
            arguments.iter().filter_map(argument_operand).collect()
        }
        E::ProgramExpression(fragment) => fragment_operands(fragment),
        _ => Vec::new(),
    }
}

fn argument_operand(argument: &SpecPureFunctionArgument) -> Option<Operand<'_>> {
    match argument {
        SpecPureFunctionArgument::Value(value) => Some(Operand::Value(value)),
        SpecPureFunctionArgument::Integer(value) => Some(Operand::Integer(value)),
        SpecPureFunctionArgument::Algebraic(value) => Some(Operand::Algebraic(value)),
        SpecPureFunctionArgument::ObjectPointer { argument, .. } => argument_operand(argument),
        _ => None,
    }
}

fn replace_argument(
    argument: &SpecPureFunctionArgument,
    replacements: &mut impl Iterator<Item = Reference>,
) -> SpecPureFunctionArgument {
    let mut next = || replacements.next().expect("one replacement per operand");
    match argument {
        SpecPureFunctionArgument::Value(_) => SpecPureFunctionArgument::Value(next().value()),
        SpecPureFunctionArgument::Integer(_) => SpecPureFunctionArgument::Integer(next().integer()),
        SpecPureFunctionArgument::Algebraic(_) => {
            SpecPureFunctionArgument::Algebraic(next().algebraic())
        }
        SpecPureFunctionArgument::ObjectPointer {
            argument,
            object_class,
        } => SpecPureFunctionArgument::ObjectPointer {
            argument: Box::new(replace_argument(argument, replacements)),
            object_class: object_class.clone(),
        },
        argument => argument.clone(),
    }
}

/// The element indexes along a by-value aggregate's projection path.
fn projection_indexes<'a>(pointer: &'a SpecExpression, indexes: &mut Vec<Operand<'a>>) {
    match pointer {
        SpecExpression::PointerOffset {
            pointer, elements, ..
        } => {
            projection_indexes(pointer, indexes);
            indexes.push(Operand::Value(elements));
        }
        SpecExpression::Subobject { pointer, .. } => projection_indexes(pointer, indexes),
        _ => {}
    }
}

fn replace_projection_indexes(
    pointer: &SpecExpression,
    replacements: &mut impl Iterator<Item = Reference>,
) -> SpecExpression {
    match pointer {
        SpecExpression::PointerOffset {
            pointer,
            byte_width,
            ..
        } => {
            let pointer = replace_projection_indexes(pointer, replacements);
            SpecExpression::PointerOffset {
                pointer: Box::new(pointer),
                elements: Box::new(replacements.next().expect("an index").value()),
                byte_width: *byte_width,
            }
        }
        SpecExpression::Subobject { pointer, width } => SpecExpression::Subobject {
            pointer: Box::new(replace_projection_indexes(pointer, replacements)),
            width: *width,
        },
        pointer => pointer.clone(),
    }
}

/// The value operands of a C fragment's root operator. A place under `&`
/// keeps its shape; its indexes and the pointers it reads through are the
/// operands. `&&`, `||` and `?:` read an operand only under a guard and are
/// lowered by [`fragment_conditional`] instead.
fn fragment_operands(fragment: &ProgramExpression) -> Vec<Operand<'_>> {
    use ProgramExpression as P;
    match fragment {
        P::Add(left, right)
        | P::Subtract(left, right)
        | P::Multiply(left, right)
        | P::Divide(left, right)
        | P::Remainder(left, right)
        | P::ShiftLeft(left, right)
        | P::RustShiftLeft(left, right)
        | P::RustShiftRight(left, right)
        | P::ShiftRight(left, right)
        | P::BitwiseAnd(left, right)
        | P::BitwiseOr(left, right)
        | P::BitwiseXor(left, right)
        | P::LessThan(left, right)
        | P::LessEqual(left, right)
        | P::GreaterThan(left, right)
        | P::GreaterEqual(left, right)
        | P::Equal(left, right)
        | P::NotEqual(left, right) => vec![Operand::Fragment(left), Operand::Fragment(right)],
        P::Negate(operand)
        | P::FloatNegate(operand)
        | P::BitwiseNot(operand)
        | P::Not(operand)
        | P::Load(operand) => vec![Operand::Fragment(operand)],
        P::FloatClassification { expression, .. } => vec![Operand::Fragment(expression)],
        P::TypedLoad { pointer, .. }
        | P::PointerOffsetBytes { pointer, .. }
        | P::Subobject { pointer, .. } => vec![Operand::Fragment(pointer)],
        P::Pack { value, .. } | P::EnumProject { value, .. } | P::EnumField { value, .. } => {
            vec![Operand::Fragment(value)]
        }
        P::EnumConstruct { fields, .. } => fields.iter().map(Operand::Fragment).collect(),
        // A variable base names the object read; only the index is a value.
        P::Index(base, index) => {
            let mut operands = Vec::new();
            if !matches!(base.as_ref(), P::Variable(_)) {
                operands.push(Operand::Fragment(base));
            }
            operands.push(Operand::Fragment(index));
            operands
        }
        P::AddressOf(place) | P::CheckedObjectAddress(_, place) => {
            let mut operands = Vec::new();
            place_operands(place, &mut operands);
            operands
        }
        _ => Vec::new(),
    }
}

fn place_operands<'a>(place: &'a ProgramExpression, operands: &mut Vec<Operand<'a>>) {
    match place {
        ProgramExpression::Index(base, index) => {
            place_operands(base, operands);
            operands.push(Operand::Fragment(index));
        }
        ProgramExpression::Load(pointer) => operands.push(Operand::Fragment(pointer)),
        _ => {}
    }
}

fn replace_place(
    place: &ProgramExpression,
    replacements: &mut impl Iterator<Item = Reference>,
) -> ProgramExpression {
    match place {
        ProgramExpression::Index(base, _) => {
            let base = replace_place(base, replacements);
            ProgramExpression::Index(
                Box::new(base),
                Box::new(replacements.next().expect("an index").fragment()),
            )
        }
        ProgramExpression::Load(_) => {
            ProgramExpression::Load(Box::new(replacements.next().expect("a pointer").fragment()))
        }
        place => place.clone(),
    }
}

fn replace_fragment(
    fragment: &ProgramExpression,
    replacements: &mut impl Iterator<Item = Reference>,
) -> ProgramExpression {
    use ProgramExpression as P;
    let mut next = || {
        Box::new(
            replacements
                .next()
                .expect("one replacement per operand")
                .fragment(),
        )
    };
    match fragment {
        P::Add(..) => P::Add(next(), next()),
        P::Subtract(..) => P::Subtract(next(), next()),
        P::Multiply(..) => P::Multiply(next(), next()),
        P::Divide(..) => P::Divide(next(), next()),
        P::Remainder(..) => P::Remainder(next(), next()),
        P::ShiftLeft(..) => P::ShiftLeft(next(), next()),
        P::RustShiftLeft(..) => P::RustShiftLeft(next(), next()),
        P::RustShiftRight(..) => P::RustShiftRight(next(), next()),
        P::ShiftRight(..) => P::ShiftRight(next(), next()),
        P::BitwiseAnd(..) => P::BitwiseAnd(next(), next()),
        P::BitwiseOr(..) => P::BitwiseOr(next(), next()),
        P::BitwiseXor(..) => P::BitwiseXor(next(), next()),
        P::LessThan(..) => P::LessThan(next(), next()),
        P::LessEqual(..) => P::LessEqual(next(), next()),
        P::GreaterThan(..) => P::GreaterThan(next(), next()),
        P::GreaterEqual(..) => P::GreaterEqual(next(), next()),
        P::Equal(..) => P::Equal(next(), next()),
        P::NotEqual(..) => P::NotEqual(next(), next()),
        P::Negate(_) => P::Negate(next()),
        P::FloatNegate(_) => P::FloatNegate(next()),
        P::BitwiseNot(_) => P::BitwiseNot(next()),
        P::Not(_) => P::Not(next()),
        P::Load(_) => P::Load(next()),
        P::FloatClassification { classification, .. } => P::FloatClassification {
            expression: next(),
            classification: *classification,
        },
        P::TypedLoad {
            value_type,
            volatile,
            pointee_constant,
            access_class,
            source,
            ..
        } => P::TypedLoad {
            pointer: next(),
            value_type: *value_type,
            volatile: *volatile,
            pointee_constant: *pointee_constant,
            access_class: access_class.clone(),
            source: source.clone(),
        },
        P::PointerOffsetBytes { bytes, .. } => P::PointerOffsetBytes {
            pointer: next(),
            bytes: *bytes,
        },
        P::Subobject { width, .. } => P::Subobject {
            pointer: next(),
            width: *width,
        },
        P::Pack { observation, .. } => P::Pack {
            observation: observation.clone(),
            value: next(),
        },
        P::EnumProject { projection, .. } => P::EnumProject {
            projection: projection.clone(),
            value: next(),
        },
        P::EnumField { variant, index, .. } => P::EnumField {
            value: next(),
            variant: variant.clone(),
            index: *index,
        },
        P::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => P::EnumConstruct {
            enum_type: *enum_type,
            variant: variant.clone(),
            fields: fields.iter().map(|_| *next()).collect(),
        },
        P::Index(base, _) => {
            let base = if matches!(base.as_ref(), P::Variable(_)) {
                base.clone()
            } else {
                next()
            };
            P::Index(base, next())
        }
        P::AddressOf(place) => P::AddressOf(Box::new(replace_place(place, replacements))),
        P::CheckedObjectAddress(extent, place) => {
            P::CheckedObjectAddress(*extent, Box::new(replace_place(place, replacements)))
        }
        fragment => fragment.clone(),
    }
}

/// `expression` with each operand, in [`operands`] order, replaced by the
/// next of `replacements`.
fn replace_operands(
    expression: &SpecExpression,
    replacements: &mut impl Iterator<Item = Reference>,
) -> SpecExpression {
    use SpecExpression as E;
    let mut next = || {
        Box::new(
            replacements
                .next()
                .expect("one replacement per operand")
                .value(),
        )
    };
    match expression {
        E::Add(..) => E::Add(next(), next()),
        E::Subtract(..) => E::Subtract(next(), next()),
        E::Multiply(..) => E::Multiply(next(), next()),
        E::Divide(..) => E::Divide(next(), next()),
        E::Remainder(..) => E::Remainder(next(), next()),
        E::ShiftLeft(..) => E::ShiftLeft(next(), next()),
        E::RustShiftLeft(..) => E::RustShiftLeft(next(), next()),
        E::RustShiftRight(..) => E::RustShiftRight(next(), next()),
        E::ShiftRight(..) => E::ShiftRight(next(), next()),
        E::BitwiseAnd(..) => E::BitwiseAnd(next(), next()),
        E::BitwiseOr(..) => E::BitwiseOr(next(), next()),
        E::BitwiseXor(..) => E::BitwiseXor(next(), next()),
        E::Negate(_) => E::Negate(next()),
        E::BitwiseNot(_) => E::BitwiseNot(next()),
        E::Cast(_, target) => E::Cast(next(), *target),
        E::PointerCoercion(_, target) => E::PointerCoercion(next(), *target),
        E::SliceLength(_) => E::SliceLength(next()),
        E::SliceData(_) => E::SliceData(next()),
        E::SliceFromRawParts { .. } => E::SliceFromRawParts {
            data: next(),
            count: next(),
        },
        E::NarrowArithmetic(operator, format) => {
            E::NarrowArithmetic(Box::new(replace_operands(operator, replacements)), *format)
        }
        E::MemoryLoad {
            point,
            value_type,
            exact,
            ..
        } => E::MemoryLoad {
            point: point.clone(),
            pointer: next(),
            value_type: *value_type,
            exact: *exact,
        },
        E::Subobject { width, .. } => E::Subobject {
            pointer: next(),
            width: *width,
        },
        E::PointerOffset { byte_width, .. } => {
            let pointer = next();
            E::PointerOffset {
                pointer,
                elements: next(),
                byte_width: *byte_width,
            }
        }
        E::Requires { requirement, .. } => E::Requires {
            requirement: requirement.clone(),
            value: next(),
        },
        E::IntegerToMachine { destination, .. } => E::IntegerToMachine {
            value: Box::new(replacements.next().expect("an Integer operand").integer()),
            destination: *destination,
        },
        E::CountedResourceCount { name, arguments } => E::CountedResourceCount {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| argument.as_ref().map(|_| *next()))
                .collect(),
        },
        E::ObjectAddress(address) => {
            let mut address = address.as_ref().clone();
            address.base = next();
            E::ObjectAddress(Box::new(address))
        }
        E::RangeFold {
            accumulator,
            item,
            body,
            ..
        } => {
            let start = next();
            let end = next();
            E::RangeFold {
                start,
                end,
                initial: next(),
                accumulator: accumulator.clone(),
                item: item.clone(),
                body: body.clone(),
            }
        }
        E::AggregateFieldValue {
            parameter,
            pointer,
            value_type,
        } => E::AggregateFieldValue {
            parameter: parameter.clone(),
            pointer: Box::new(replace_projection_indexes(pointer, replacements)),
            value_type: *value_type,
        },
        E::PureFunctionApplication {
            call,
            pointer_result,
            result_object_class,
        } => E::PureFunctionApplication {
            call: call.map(|argument| replace_argument(argument, replacements)),
            pointer_result: pointer_result.clone(),
            result_object_class: result_object_class.clone(),
        },
        E::ProgramExpression(fragment) => {
            E::ProgramExpression(replace_fragment(fragment, replacements))
        }
        expression => expression.clone(),
    }
}

/// A prefix of evaluated operands: their values bound to fresh names, and
/// the facts and obligations their evaluation produced.
#[derive(Clone)]
struct Operands {
    /// What the places among the operands claim ([`place_operand`]).
    claims: Vec<Proposition>,
    state: ExecutionState,
    values: crate::persistent::PersistentMap<BindingName, KernelTerm>,
    algebraic: BTreeMap<BindingName, AlgebraicTerm>,
    integers: Vec<(Variable, IntegerResult)>,
    references: Vec<Reference>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    context: PureFactContext,
}

/// An operand path: what one evaluation of an operand produced.
struct OperandPath {
    reference: Reference,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
}

/// Evaluate one operand as an ordinary term and give each path's value a
/// reference that owes nothing, binding it in `prefix` where it needs a name.
fn operand_paths(
    scope: SpecScope<'_>,
    operand: Operand<'_>,
    prefix: &mut Operands,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<(Operands, OperandPath)>> {
    let mut result = Vec::new();
    match operand {
        Operand::Value(value) => {
            for path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                value,
                &prefix.context,
                budget,
            )? {
                let mut next = prefix.clone();
                let reference = operand_reference(path.value, &mut next.state, &mut next.values);
                result.push((
                    next,
                    OperandPath {
                        reference: Reference::Value(reference),
                        facts: path.facts,
                        obligations: path.obligations,
                    },
                ));
            }
        }
        Operand::Fragment(fragment) => {
            for path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                &SpecExpression::ProgramExpression(fragment.clone()),
                &prefix.context,
                budget,
            )? {
                let next = prefix.clone();
                // A C fragment reads its operands as C values, not names: the
                // operand's value is substituted natively.
                let reference = ProgramExpression::value(path.value);
                result.push((
                    next,
                    OperandPath {
                        reference: Reference::Fragment(reference),
                        facts: path.facts,
                        obligations: path.obligations,
                    },
                ));
            }
        }
        Operand::Integer(value) => {
            for path in
                evaluate_spec_integer_expression_paths_in(scope, value, &prefix.context, budget)?
            {
                let mut next = prefix.clone();
                // Bound only while the root is evaluated, and substituted by
                // its value there, so a binder identity serves; proof-side
                // evaluation may not invent an execution identity.
                let variable = budget.allocate_match_binder_variable()?;
                next.integers.push((variable, path.value));
                result.push((
                    next,
                    OperandPath {
                        reference: Reference::Integer(SpecIntegerExpression::Term(
                            IntegerTerm::Variable(variable).into(),
                        )),
                        facts: path.facts,
                        obligations: path.obligations,
                    },
                ));
            }
        }
        Operand::Algebraic(value) => {
            for path in evaluate_spec_algebraic_at_state_with_bindings_in(
                scope,
                value,
                &prefix.context,
                budget,
            )? {
                let mut next = prefix.clone();
                let name = crate::kernel::GeneratedBinderId::fresh().binding_name();
                let algebraic_type = value.algebraic_type.clone();
                next.algebraic
                    .insert(name.clone(), path.value.into_native_compat());
                result.push((
                    next,
                    OperandPath {
                        reference: Reference::Algebraic(SpecAlgebraicExpression {
                            algebraic_type,
                            node: SpecAlgebraicExpressionNode::Binding(name),
                        }),
                        facts: path.facts,
                        obligations: path.obligations,
                    },
                ));
            }
        }
    }
    Ok(result)
}

/// Whether the root is an element's address, `&p[i]`. C defines it only inside
/// the pointer's object, or one past its end. Execution lets it through where
/// the state does not know that object, since the access through it is refused,
/// so what evaluation owes is not the claim: one source would be true in a
/// state that knows less and false in one that knows more. The form alone
/// refuses it, whatever the state knows.
fn claims_element_address(expression: &SpecExpression) -> bool {
    use ProgramExpression as P;
    matches!(
        expression,
        SpecExpression::ProgramExpression(
            P::AddressOf(place) | P::CheckedObjectAddress(_, place),
        ) if matches!(place.as_ref(), P::Index(..))
    )
}

/// Whether the root is an address: `&p->f`, which claims that `p`'s bounds
/// cover the member.
fn claims_address(expression: &SpecExpression) -> bool {
    matches!(
        expression,
        SpecExpression::ObjectAddress(_)
            | SpecExpression::ProgramExpression(
                ProgramExpression::AddressOf(_)
                    | ProgramExpression::CheckedObjectAddress(..)
                    | ProgramExpression::Subobject { .. }
            )
    )
}

/// Whether `operand` is a place already selected from an object, such as the
/// `p->f` of `&p->f.g` or `&p->f[i].g`. C forms the whole place at once, so
/// the address claims its selections too. As an ordinary term the place would
/// name an address and owe nothing.
fn selects_member(operand: &SpecExpression) -> bool {
    fn fragment(place: &ProgramExpression) -> bool {
        match place {
            ProgramExpression::Subobject { .. } => true,
            ProgramExpression::PointerOffsetBytes { pointer, .. } => fragment(pointer),
            ProgramExpression::Cast { expression, .. } => fragment(expression),
            ProgramExpression::Add(left, right) => fragment(left) || fragment(right),
            ProgramExpression::Subtract(left, _) => fragment(left),
            _ => false,
        }
    }
    match operand {
        SpecExpression::Subobject { .. } | SpecExpression::ObjectAddress(_) => true,
        SpecExpression::PointerOffset { pointer, .. }
        | SpecExpression::PointerCoercion(pointer, _)
        | SpecExpression::Cast(pointer, _) => selects_member(pointer),
        SpecExpression::ProgramExpression(place) => fragment(place),
        _ => false,
    }
}

/// Whether `operand` forms an address, `&p->f` or `p + i`, under any
/// conversions. The caller has checked that its value is a pointer.
fn forms_address(operand: &SpecExpression) -> bool {
    match operand {
        SpecExpression::PointerOffset { .. } => true,
        SpecExpression::PointerCoercion(pointer, _) | SpecExpression::Cast(pointer, _) => {
            forms_address(pointer)
        }
        SpecExpression::ProgramExpression(
            ProgramExpression::PointerOffsetBytes { .. }
            | ProgramExpression::Add(..)
            | ProgramExpression::Subtract(..),
        ) => true,
        _ => claims_address(operand) || selects_member(operand),
    }
}

/// A selected place an address-forming root displaces or narrows, evaluated
/// as `defined` of it: its value is the operand and its claim is the root's.
fn place_operand<'a>(
    root: &SpecExpression,
    operand: &Operand<'a>,
) -> Option<std::borrow::Cow<'a, SpecExpression>> {
    let forms_address = claims_address(root)
        || matches!(
            root,
            SpecExpression::Subobject { .. } | SpecExpression::PointerOffset { .. }
        )
        || matches!(
            root,
            SpecExpression::ProgramExpression(
                ProgramExpression::PointerOffsetBytes { .. }
                    | ProgramExpression::Add(..)
                    | ProgramExpression::Subtract(..)
            )
        );
    let place = match operand {
        _ if !forms_address => return None,
        Operand::Value(value) => std::borrow::Cow::Borrowed(*value),
        Operand::Fragment(fragment) => {
            std::borrow::Cow::Owned(SpecExpression::ProgramExpression((*fragment).clone()))
        }
        Operand::Integer(_) | Operand::Algebraic(_) => return None,
    };
    selects_member(&place).then_some(place)
}

/// The evaluated pointer `p + i` and `p - i` displace, and the element width.
fn displaced_pointer(expression: &SpecExpression) -> Option<(&Pointer, u32)> {
    fn object(value: &crate::kernel::StoredProgramValue) -> Option<(&Pointer, u32)> {
        let pointer = value.pointer()?;
        let ty = pointer.program_type();
        // A `void *` steps by one byte, as in C.
        if ty == ProgramType::Void.ptr() {
            return Some((pointer, 1));
        }
        let element = ty.pointee_type()?;
        ty.is_object_pointer()
            .then(|| (pointer, element.byte_width().max(1)))
    }
    match expression {
        SpecExpression::PointerOffset {
            pointer: operand,
            byte_width,
            ..
        } => match operand.as_ref() {
            SpecExpression::Value(value) => value.pointer().map(|pointer| (pointer, *byte_width)),
            _ => None,
        },
        SpecExpression::Add(left, right) | SpecExpression::Subtract(left, right) => {
            match (left.as_ref(), right.as_ref()) {
                (SpecExpression::Value(left), _) if object(left).is_some() => object(left),
                (_, SpecExpression::Value(right)) => object(right),
                _ => None,
            }
        }
        SpecExpression::ProgramExpression(
            ProgramExpression::Add(left, right) | ProgramExpression::Subtract(left, right),
        ) => match (left.as_ref(), right.as_ref()) {
            (ProgramExpression::Value(left), _) if object(left).is_some() => object(left),
            (_, ProgramExpression::Value(right)) => object(right),
            _ => None,
        },
        _ => None,
    }
}

/// The claim of a subtraction whose evaluated pointers are written too far
/// apart: the retained distance fact, as for any pair, rather than a refusal.
fn out_of_range_distance(expression: &SpecExpression) -> Option<Proposition> {
    let (left, right) = match expression {
        SpecExpression::Subtract(left, right) => match (left.as_ref(), right.as_ref()) {
            (SpecExpression::Value(left), SpecExpression::Value(right)) => (left, right),
            _ => return None,
        },
        SpecExpression::ProgramExpression(ProgramExpression::Subtract(left, right)) => {
            match (left.as_ref(), right.as_ref()) {
                (ProgramExpression::Value(left), ProgramExpression::Value(right)) => (left, right),
                _ => return None,
            }
        }
        _ => return None,
    };
    crate::kernel::eval::out_of_range_distance_proposition(left.pointer()?, right.pointer()?)
}

/// A specification's narrowing to a member, over its evaluated pointer, as
/// C's own member selection, whose domain is the claim. As a term the
/// narrowing names an address and owes nothing.
fn member_selection(expression: &SpecExpression) -> Option<SpecExpression> {
    let SpecExpression::Subobject { pointer, width } = expression else {
        return None;
    };
    let pointer = match pointer.as_ref() {
        SpecExpression::Value(value) => ProgramExpression::value(value.clone()),
        SpecExpression::ProgramExpression(pointer) => pointer.clone(),
        _ => return None,
    };
    Some(SpecExpression::ProgramExpression(
        ProgramExpression::Subobject {
            pointer: Box::new(pointer),
            width: *width,
        },
    ))
}

fn operation(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<DefinedPath>> {
    let operand_expressions = operands(expression);
    // Operands that are already values owe nothing and need no binding: the
    // root evaluated as written is the same evaluation.
    if operand_expressions.iter().all(|operand| {
        matches!(
            operand,
            Operand::Value(SpecExpression::Value(_))
                | Operand::Fragment(ProgramExpression::Value(_))
        )
    }) {
        let path = root(
            scope,
            expression,
            &[],
            ExecutionFacts::new(),
            Vec::new(),
            assumptions,
            budget,
        )?;
        return Ok(path.into_iter().collect());
    }
    let mut prefixes = vec![Operands {
        claims: Vec::new(),
        state: scope.state.clone(),
        values: scope.values.cloned().unwrap_or_default(),
        algebraic: scope.algebraic_bindings.clone(),
        integers: Vec::new(),
        references: Vec::new(),
        facts: ExecutionFacts::new(),
        obligations: Vec::new(),
        context: assumptions.clone(),
    }];
    for operand in operand_expressions {
        let mut extended = Vec::new();
        for mut prefix in prefixes {
            let evaluated = match place_operand(expression, &operand) {
                Some(place) => place_paths(scope, &place, &operand, &prefix, budget)?,
                None => operand_paths(scope, operand, &mut prefix, budget)?,
            };
            for (mut next, path) in evaluated {
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                    &prefix.facts,
                    &prefix.obligations,
                    &path.facts,
                    &path.obligations,
                    assumptions,
                    &prefix.context,
                ) else {
                    continue;
                };
                next.context = assumptions_with_path_context(assumptions, &facts, &obligations);
                next.facts = facts;
                next.obligations = obligations;
                next.references.push(path.reference);
                extended.push(next);
            }
        }
        prefixes = extended;
    }
    let mut result = Vec::new();
    for prefix in prefixes {
        let root_expression = replace_operands(expression, &mut prefix.references.into_iter());
        let root_scope = SpecScope {
            state: &prefix.state,
            values: Some(&prefix.values),
            algebraic_bindings: &prefix.algebraic,
            ..scope
        };
        let Some(mut path) = root(
            root_scope,
            &root_expression,
            &prefix.integers,
            prefix.facts,
            prefix.obligations,
            assumptions,
            budget,
        )?
        else {
            continue;
        };
        if !prefix.claims.is_empty() {
            path.claim = proposition_and_all(
                prefix
                    .claims
                    .into_iter()
                    .chain(std::iter::once(path.claim))
                    .filter(|claim| !is_true(claim))
                    .collect(),
            );
        }
        result.push(path);
    }
    Ok(result)
}

/// Evaluate a selected place, keeping its claim beside its value.
fn place_paths(
    scope: SpecScope<'_>,
    place: &SpecExpression,
    operand: &Operand<'_>,
    prefix: &Operands,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<(Operands, OperandPath)>> {
    let mut result = Vec::new();
    for path in paths(scope, place, &prefix.context, budget)? {
        let Some(value) = path.value else {
            // A place with several values has no single claim to state.
            budget.drop_unevaluated_spec_path(RuntimeError::ElementAddressDefinedness);
            continue;
        };
        let mut next = prefix.clone();
        next.claims.push(path.claim);
        let reference = match operand {
            Operand::Fragment(_) => Reference::Fragment(ProgramExpression::value(value)),
            _ => Reference::Value(operand_reference(value, &mut next.state, &mut next.values)),
        };
        result.push((
            next,
            OperandPath {
                reference,
                facts: path.facts,
                obligations: path.obligations,
            },
        ));
    }
    Ok(result)
}

/// An expression that reads an evaluated operand's value and owes nothing. A
/// native value, and a shared pointer through its retained native pointer, is
/// that value itself, which keeps its C type, including a pointer's provenance
/// and element width. Any other shared root is bound to a fresh generated
/// name, which reads that same root.
fn operand_reference(
    value: SpecValue,
    state: &mut ExecutionState,
    values: &mut crate::persistent::PersistentMap<BindingName, KernelTerm>,
) -> SpecExpression {
    match value {
        SpecValue::Native(value) => SpecExpression::value(value),
        // A pointer's arithmetic reads its element width from its type, which
        // its retained native pointer keeps and a generated name does not.
        SpecValue::Shared(root) if root.old_pointer_value().is_some() => {
            SpecExpression::value(SpecValue::Shared(root).into_native())
        }
        value => {
            let name = crate::kernel::GeneratedBinderId::fresh().binding_name();
            bindings::bind_value(&name, value, state, values);
            SpecExpression::ProgramExpression(ProgramExpression::Variable(name))
        }
    }
}

/// Evaluate a root over already-evaluated operands, from no facts and with
/// C's evaluation rules. Its conditions are the claim; the operands' facts
/// and obligations are carried unchanged. `None`, counted as unevaluated so
/// the clause is refused, where neither the claim nor its negation is known.
fn root(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    integers: &[(Variable, IntegerResult)],
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<DefinedPath>> {
    if claims_element_address(expression) {
        budget.drop_unevaluated_spec_path(RuntimeError::ElementAddressDefinedness);
    }
    // The root reads the caller's Integer binders and its own operands'.
    let mut bindings = budget.integer_bindings.clone();
    bindings.extend(integers.iter().cloned());
    let mut checked = SpecEvaluation::checked(budget);
    checked.program_definedness = true;
    checked.integer_bindings = bindings;
    let selection = member_selection(expression);
    let expression = selection.as_ref().unwrap_or(expression);
    let mut context = definedness_context(assumptions).claim_pointer_distance();
    if claims_address(expression) || displaced_pointer(expression).is_some() {
        context = context.claim_member_coverage();
    }
    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        expression,
        &context,
        &mut checked,
    )?;
    let value = match paths.as_slice() {
        [path] => Some(path.value.clone()),
        _ => None,
    };
    let Some(mut claim) = definedness_claim(paths) else {
        if let Some(claim) = out_of_range_distance(expression) {
            return Ok(Some(DefinedPath {
                claim,
                value: None,
                facts,
                obligations,
            }));
        }
        budget.count_unevaluated_spec_path();
        return Ok(None);
    };
    if let Some((pointer, byte_width)) = displaced_pointer(expression) {
        let claims = match value.clone().map(SpecValue::into_native) {
            Some(ProgramValue::Pointer(result)) => crate::kernel::eval::pointer_position_claims(
                scope.state,
                pointer,
                result.address(),
                byte_width,
                &definedness_context(assumptions),
            ),
            // A pointer difference forms no position.
            Some(_) => Some(Vec::new()),
            None => None,
        };
        let Some(claims) = claims else {
            budget.drop_unevaluated_spec_path(RuntimeError::ElementAddressDefinedness);
            return Ok(None);
        };
        claim = proposition_and_all(
            (!is_true(&claim))
                .then_some(claim)
                .into_iter()
                .chain(claims)
                .filter(|claim| claim.literal_condition() != Some((true, true)))
                .collect(),
        );
    }
    Ok(Some(DefinedPath {
        claim,
        value,
        facts,
        obligations,
    }))
}

/// A conversion to its operand's own type is no operation: the claim is the
/// operand's. Any other conversion is the root operation, and the operand's
/// claim is owed like any operand's domain.
fn conversion(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    operand: &SpecExpression,
    target: ProgramType,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<DefinedPath>> {
    let mut result = Vec::new();
    for inner in paths(scope, operand, assumptions, budget)? {
        let Some(value) = inner.value.clone() else {
            // Several root values: evaluate the conversion as an operation.
            result.extend(operation(scope, expression, assumptions, budget)?);
            continue;
        };
        if value.program_type() == target {
            result.push(inner);
            continue;
        }
        let mut obligations = inner.obligations;
        // Converting an address is no operation of its own: the converted
        // address still claims what the address does.
        let place = value.pointer().is_some() && forms_address(operand);
        let claim = place.then(|| inner.claim.clone());
        if !place && !is_true(&inner.claim) {
            obligations.push(ProofObligation::evaluation_domain(inner.claim));
        }
        let mut state = scope.state.clone();
        let mut values = scope.values.cloned().unwrap_or_default();
        let reference = operand_reference(value, &mut state, &mut values);
        let root_expression = replace_conversion_operand(expression, reference);
        let Some(mut path) = root(
            SpecScope {
                state: &state,
                values: Some(&values),
                ..scope
            },
            &root_expression,
            &[],
            inner.facts,
            obligations,
            assumptions,
            budget,
        )?
        else {
            continue;
        };
        if let Some(claim) = claim.filter(|claim| !is_true(claim)) {
            path.claim = if is_true(&path.claim) {
                claim
            } else {
                proposition_and_all(vec![claim, path.claim])
            };
        }
        result.push(path);
    }
    Ok(result)
}

fn replace_conversion_operand(
    expression: &SpecExpression,
    operand: SpecExpression,
) -> SpecExpression {
    match expression {
        SpecExpression::Cast(_, target) => SpecExpression::Cast(Box::new(operand), *target),
        SpecExpression::PointerCoercion(_, target) => {
            SpecExpression::PointerCoercion(Box::new(operand), *target)
        }
        _ => unreachable!("a conversion"),
    }
}

fn is_true(proposition: &Proposition) -> bool {
    proposition.literal_condition() == Some((true, true))
}

fn negation(proposition: &Proposition) -> Proposition {
    match proposition {
        Proposition::ConditionIs(condition, value) => {
            Proposition::condition_is(condition.clone(), !value)
        }
        proposition => Proposition::Not(Box::new(proposition.clone())),
    }
}

/// `if c { x } else { y }` reads only its selected branch: the claim is
/// `(c implies defined(x)) and (not c implies defined(y))`, and each branch's
/// obligations are owed only under its own side of the condition.
/// `(holds implies then) and (fails implies else)`, where a branch that
/// claims nothing contributes nothing.
fn guarded_claim(
    holds: &Proposition,
    then_claim: &Proposition,
    fails: &Proposition,
    else_claim: &Proposition,
) -> Proposition {
    let implication = |guard: &Proposition, claim: &Proposition| {
        (!is_true(claim))
            .then(|| Proposition::Implies(Box::new(guard.clone()), Box::new(claim.clone())))
    };
    match (
        implication(holds, then_claim),
        implication(fails, else_claim),
    ) {
        (Some(left), Some(right)) => Proposition::And(Box::new(left), Box::new(right)),
        (Some(claim), None) | (None, Some(claim)) => claim,
        (None, None) => then_claim.clone(),
    }
}

fn conditional(
    scope: SpecScope<'_>,
    condition: &SpecProposition,
    then_branch: &SpecExpression,
    else_branch: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<DefinedPath>> {
    let mut result = Vec::new();
    for condition_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        condition,
        assumptions,
        budget,
    )? {
        let context = assumptions_with_path_context(
            assumptions,
            &condition_path.facts,
            &condition_path.obligations,
        );
        let holds = condition_path.proposition.clone();
        let fails = negation(&holds);
        let then_paths = paths(
            scope,
            then_branch,
            &context.clone().assume_proposition(holds.clone()),
            budget,
        )?;
        let else_paths = paths(
            scope,
            else_branch,
            &context.clone().assume_proposition(fails.clone()),
            budget,
        )?;
        for then_path in &then_paths {
            for else_path in &else_paths {
                let mut guarded = guard_right_obligations(&holds, then_path.obligations.clone());
                guarded.extend(guard_right_obligations(
                    &fails,
                    else_path.obligations.clone(),
                ));
                // Each branch's path conditions are owed where it is taken.
                let mut branch_facts = guard_right_facts(&holds, &then_path.facts, &mut guarded);
                branch_facts.extend_shared(&guard_right_facts(
                    &fails,
                    &else_path.facts,
                    &mut guarded,
                ));
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                    &condition_path.facts,
                    &condition_path.obligations,
                    &branch_facts,
                    &guarded,
                    assumptions,
                    &context,
                ) else {
                    continue;
                };
                result.push(DefinedPath {
                    claim: guarded_claim(&holds, &then_path.claim, &fails, &else_path.claim),
                    value: None,
                    facts,
                    obligations,
                });
            }
        }
    }
    Ok(result)
}

#[cfg(test)]
#[path = "operation_defined_tests.rs"]
mod tests;
