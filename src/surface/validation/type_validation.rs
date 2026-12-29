use super::*;
use crate::surface::integer_inference::{is_literal_expression, range_item_type};

/// Visit right operands from the outside in, then the leftmost operand.
/// Check the depth before parsing literals on the ordinary shallow path.
pub(in crate::surface) fn deep_add_operands(
    expression: &SyntaxTerm,
) -> Option<impl Iterator<Item = &SyntaxTerm>> {
    let spine = std::iter::successors(Some(expression), |term| match term {
        SyntaxTerm::Add(left, _) => Some(left.as_ref()),
        _ => None,
    });
    // The fast path starts at the 129th addition.
    if !matches!(spine.clone().nth(128)?, SyntaxTerm::Add(..)) {
        return None;
    }
    Some(spine.map(|term| match term {
        SyntaxTerm::Add(_, right) => right.as_ref(),
        leaf => leaf,
    }))
}

fn literal_interface_type(value: u64) -> InterfaceType {
    if value <= i32::MAX as u64 {
        InterfaceType::Int32
    } else if value <= i64::MAX as u64 {
        InterfaceType::Int64(LongRank::Long)
    } else {
        InterfaceType::UInt64(LongRank::Long)
    }
}

fn deep_literal_add_type(expression: &SyntaxTerm) -> Option<InterfaceType> {
    let mut result = None;
    for operand in deep_add_operands(expression)? {
        let SyntaxTerm::IntegerLiteral(value) = operand else {
            return None;
        };
        let ty = literal_interface_type(value.parse().ok()?);
        result = arithmetic_result_type(result, Some(ty)).or(Some(ty));
    }
    result
}

// A qualified reference keeps its full written name in the scalar type
// environment. A lexical binder cannot shadow a qualified name. Retain
// this distinction when projecting the free names of a nested scope.
pub(super) fn qualified_program_name(name: &str) -> SurfaceBinder {
    SurfaceBinder::Written(format!("program::{name}"))
}

impl ReferencedBinding for SurfaceBinder {
    fn qualified(name: &str) -> Option<Self> {
        Some(qualified_program_name(name))
    }

    fn program(name: &crate::kernel::BindingName) -> Option<Self> {
        match name {
            crate::kernel::BindingName::Named(name) => Some(name.into()),
            crate::kernel::BindingName::Generated(id) => Some(id.into()),
            _ => None,
        }
    }
}

fn selected_scalar_scope(
    variables: &BinderMap<InterfaceType>,
    integers: &BinderSet,
    collect: impl FnOnce(&mut BTreeSet<SurfaceBinder>),
) -> (BinderMap<InterfaceType>, BinderSet) {
    let mut names = BTreeSet::new();
    collect(&mut names);
    let mut selected_variables = BinderMap::new();
    let mut selected_integers = BinderSet::new();
    for name in names {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(ty) = variables.get(&name) {
            selected_variables.insert(name.clone(), *ty);
        }
        if integers.contains(&name) {
            selected_integers.insert(name);
        }
    }
    (selected_variables, selected_integers)
}

pub(super) fn function_signature_type_environment(
    signature: &FunctionSignature,
    include_result: bool,
) -> BinderMap<InterfaceType> {
    let mut variables = signature
        .parameters()
        .iter()
        .flat_map(|parameter| {
            let name = parameter.name();
            let ty = parameter.interface_type();
            [
                (SurfaceBinder::from(name), ty),
                (qualified_program_name(name), ty),
            ]
        })
        .collect::<BinderMap<_>>();
    if include_result && signature.return_type() != InterfaceType::Void {
        variables.insert("result".to_string(), signature.return_type());
    }
    if let Some(exceptional_type) = signature.exceptional_type() {
        variables.insert("exception".to_string(), exceptional_type);
    }
    variables
}

pub(super) fn theorem_type_environment(theorem: &TheoremDefinition) -> BinderMap<InterfaceType> {
    theorem
        .parameters()
        .iter()
        .filter_map(|parameter| {
            // Keep the rigid carrier for a generic argument when a call's
            // result type also depends on that argument. The logical check
            // has already checked the parameter in its declaration scope.
            let ty = match parameter.click_type() {
                ClickType::Parameter(name) => {
                    InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(name))
                }
                ty => ty.interface_type()?,
            };
            Some((parameter.name().to_string(), ty))
        })
        .collect()
}

/// The scalar pass also visits uninstantiated theorem clauses. A rigid
/// parameter is evidence for generic inference, but its machine category
/// is known only at a concrete application (e.g. an interval index in
/// separation::contains_rebase). An enum has a fixed category even though
/// it also uses a named carrier.
fn can_check_integer_at_instantiation(ty: InterfaceType) -> bool {
    machine_integer_source_type(ty)
        || matches!(ty, InterfaceType::Parameter(name) if name.algebraic_type().is_parameter())
}

// A rigid parameter is checked against its lexical bound by the
// algebraic validator. This scalar pass has no access to those bounds,
// just as for a program carrier in can_check_integer_at_instantiation.
fn can_observe_algebraic_integer(application: &AlgebraicTypeApplication) -> bool {
    application.rigid || (application.name() == "Nat" && application.arguments().is_empty())
}

pub(super) fn validate_proposition_expression_types(
    proposition: &SyntaxProposition,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    for proposition in super::proposition_leaves(proposition) {
        validate_proposition_expression_types_one(
            proposition,
            variables,
            None,
            click_functions,
            context,
        )?;
    }
    Ok(())
}

/// Returns whether the predicate was handled. Other calls have different
/// validation rules in definitions and ordinary propositions.
pub(super) fn validate_builtin_predicate(
    name: &str,
    arguments: &[SyntaxTerm],
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<bool, ClickError> {
    if name == "held" {
        let [mutex] = arguments else {
            return Err(ClickError::new(format!(
                "held expects one mutex pointer in {context}, got {}",
                arguments.len()
            )));
        };
        let actual = infer_contract_expression_type(mutex, variables, click_functions, context)?;
        if !actual.is_some_and(InterfaceType::is_object_pointer) {
            return Err(ClickError::new(format!(
                "held expects a mutex pointer in {context}"
            )));
        }
        return Ok(true);
    }
    if name == "little_endian" {
        return if arguments.is_empty() {
            Ok(true)
        } else {
            Err(ClickError::new("little_endian expects no arguments"))
        };
    }
    if name == "same_allocation" {
        let [left, right] = arguments else {
            return Err(ClickError::new(format!(
                "same_allocation expects two pointer arguments in {context}, got {}",
                arguments.len()
            )));
        };
        for argument in [left, right] {
            let actual =
                infer_contract_expression_type(argument, variables, click_functions, context)?;
            if !actual.is_some_and(InterfaceType::is_object_pointer) {
                return Err(ClickError::new(format!(
                    "same_allocation expects pointer arguments in {context}, got {}",
                    actual.map_or_else(|| "an unknown type".to_string(), describe_interface_type)
                )));
            }
        }
        return Ok(true);
    }
    Ok(false)
}

fn validate_proposition_expression_types_one(
    proposition: &SyntaxProposition,
    variables: &BinderMap<InterfaceType>,
    integer_bindings: Option<&BinderSet>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    match proposition {
        SyntaxProposition::Value(expression) => require_proposition_value_type(
            infer_spec_value_type(expression, variables, click_functions, context)?,
        ),

        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => validate_comparison_expression_types(
            left,
            *operator,
            right,
            variables,
            click_functions,
            context,
        ),
        SyntaxProposition::FloatClassification { expression, .. } => {
            let actual =
                match infer_spec_value_type(expression, variables, click_functions, context)? {
                    SpecValueType::Scalar(Some(actual)) if !type_is_float(actual) => {
                        Some(describe_interface_type(actual).to_string())
                    }
                    SpecValueType::Integer => Some("Integer".to_string()),
                    SpecValueType::Algebraic(application) => {
                        Some(describe_click_type(&ClickType::Algebraic(application)))
                    }
                    _ => None,
                };
            if let Some(actual) = actual {
                return Err(ClickError::new(format!(
                    "float classification expects a float expression in {context}, got {actual}"
                )));
            }
            Ok(())
        }
        SyntaxProposition::Separate { left, right } => {
            validate_resource_subject_expression_types(left, variables, click_functions, context)?;
            validate_resource_subject_expression_types(right, variables, click_functions, context)
        }
        SyntaxProposition::ResourceViewable { resource } => {
            validate_resource_subject_expression_types(
                resource,
                variables,
                click_functions,
                context,
            )
        }
        SyntaxProposition::Contains { parent, child } => {
            validate_resource_subject_expression_types(
                parent,
                variables,
                click_functions,
                context,
            )?;
            validate_resource_subject_expression_types(child, variables, click_functions, context)
        }
        SyntaxProposition::Loadable { segment } => {
            validate_contract_segment_expression_types(segment, variables, click_functions, context)
        }
        SyntaxProposition::Defined { expression } => {
            let _ =
                infer_contract_expression_type(expression, variables, click_functions, context)?;
            Ok(())
        }
        // `is_a<T>(p)` is about the object a pointer points to.
        SyntaxProposition::IsA { pointer, .. } => {
            match infer_contract_expression_type(pointer, variables, click_functions, context)? {
                Some(pointer_type) if !pointer_type.is_thin_pointer() => {
                    Err(ClickError::new(format!(
                        "{context}: `is_a<T>(p)` expects a C pointer `p`, got `{}`",
                        crate::surface::validation::describe_click_type(&ClickType::Program(
                            pointer_type
                        ))
                    )))
                }
                _ => Ok(()),
            }
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            validate_proposition_expression_types(left, variables, click_functions, context)?;
            validate_proposition_expression_types(right, variables, click_functions, context)
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::At {
            proposition: body, ..
        } => validate_proposition_expression_types(body, variables, click_functions, context),
        SyntaxProposition::ForAll {
            click_type: ClickType::Integer,
            ..
        }
        | SyntaxProposition::Exists {
            click_type: ClickType::Integer,
            ..
        } => validate_theorem_proposition_expression_types(
            proposition,
            variables,
            &BinderSet::new(),
            click_functions,
            context,
        ),
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            body,
            ..
        }
        | SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            body,
            ..
        } => {
            if matches!(interface_type, ClickType::Algebraic(_)) {
                // Algebraic validation carries the datatype schema and
                // validates the complete body. This C-only pass has no
                // algebraic binding environment to add the name to.
                return Ok(());
            }
            let mut body_variables = variables.clone();
            body_variables.insert(
                name.clone(),
                interface_type.interface_type().ok_or_else(|| {
                    ClickError::new("only C quantifier binders are currently supported")
                })?,
            );
            validate_proposition_expression_types(body, &body_variables, click_functions, context)
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            body,
            ..
        }
        | SyntaxProposition::RangeAny {
            start,
            end,
            item,
            body,
            ..
        } => {
            let start_type =
                infer_contract_expression_type(start, variables, click_functions, context)?;
            let end_type =
                infer_contract_expression_type(end, variables, click_functions, context)?;
            if let Some(predicate) = lambdas::range_predicate(proposition) {
                let actual = infer_spec_value_type(predicate, variables, click_functions, context)?;
                require_range_predicate_type(actual, range_item_type(start_type, end_type))?;
            }
            let mut body_variables = variables.clone();
            body_variables.insert(item.clone(), range_item_type(start_type, end_type));
            validate_proposition_expression_types(body, &body_variables, click_functions, context)
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            if validate_builtin_predicate(name, arguments, variables, click_functions, context)? {
                return Ok(());
            }
            if name == "ieee_eq" {
                return validate_ieee_float_equality(
                    arguments,
                    variables,
                    click_functions,
                    context,
                );
            }
            for argument in arguments {
                // A predicate instance can carry an exact calculation.
                // Keep its caller's Integer names in scope inside it.
                if let Some(bindings) = integer_bindings {
                    infer_scoped_spec_value_type(
                        argument,
                        variables,
                        bindings,
                        click_functions,
                        context,
                        false,
                    )?;
                } else {
                    infer_spec_value_type(argument, variables, click_functions, context)?;
                }
            }
            Ok(())
        }
    }
}

/// Validate theorem propositions while retaining the separate mathematical
/// Integer context.  The ordinary validator intentionally only knows C
/// scalar types; dispatching Integer comparisons here keeps that validator in
/// place for every proposition that is still entirely C-valued.
pub(super) fn validate_theorem_proposition_expression_types(
    proposition: &SyntaxProposition,
    variables: &BinderMap<InterfaceType>,
    integer_bindings: &BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    validate_scoped_proposition_expression_types(
        proposition,
        variables,
        integer_bindings,
        click_functions,
        context,
        false,
    )
}

pub(super) fn validate_scoped_proposition_expression_types(
    proposition: &SyntaxProposition,
    variables: &BinderMap<InterfaceType>,
    integer_bindings: &BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
    check_operands: bool,
) -> Result<(), ClickError> {
    let (mut variables, mut integer_bindings) =
        selected_scalar_scope(variables, integer_bindings, |names| {
            collect_click_proposition_referenced_bindings(proposition, names);
        });
    validate_scoped_integer_proposition(
        proposition,
        &mut variables,
        &mut integer_bindings,
        click_functions,
        context,
        check_operands,
    )
}

fn validate_scoped_integer_proposition(
    proposition: &SyntaxProposition,
    variables: &mut BinderMap<InterfaceType>,
    integer_bindings: &mut BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
    check_operands: bool,
) -> Result<(), ClickError> {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::Value(SyntaxTerm::Proposition(body)) => pending.push(body),
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            proposition => validate_scoped_integer_proposition_one(
                proposition,
                variables,
                integer_bindings,
                click_functions,
                context,
                check_operands,
            )?,
        }
    }
    Ok(())
}

fn validate_scoped_integer_proposition_one(
    proposition: &SyntaxProposition,
    variables: &mut BinderMap<InterfaceType>,
    integer_bindings: &mut BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
    check_operands: bool,
) -> Result<(), ClickError> {
    match proposition {
        SyntaxProposition::PredicateCall { name, arguments }
            if click_functions.contains_key(name) =>
        {
            let actual = infer_scoped_spec_value_type(
                &SyntaxTerm::Call {
                    name: name.clone(),
                    arguments: arguments.clone(),
                },
                variables,
                integer_bindings,
                click_functions,
                context,
                false,
            )?;
            require_proposition_value_type(actual)
        }

        SyntaxProposition::Value(expression) => {
            require_proposition_value_type(infer_scoped_spec_value_type(
                expression,
                variables,
                integer_bindings,
                click_functions,
                context,
                false,
            )?)
        }
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => {
            if spells_tuple(left) || spells_tuple(right) {
                return Ok(());
            }
            let mut locals = BinderSet::new();
            let left_kind =
                integer_expression_kind(left, integer_bindings, click_functions, &mut locals);
            let right_kind =
                integer_expression_kind(right, integer_bindings, click_functions, &mut locals);
            // The scoped inference pass is needed for folds, whose binder
            // carriers are not represented by the ordinary C type map.  For
            // an algebraic match without a fold, retain the established
            // carrier check: algebraic validation has already resolved each
            // constructor binding, while this pass intentionally has no
            // datatype schema to distinguish same-named C and Integer fields.
            let mut has_range_fold = false;
            let mut has_algebraic_match = false;
            let mut has_conditional = false;
            // A lambda alone requires scoped inference. Otherwise gather
            // the remaining shape information in the same pass.
            let has_lambda = [left, right].into_iter().any(|operand| {
                any_scoped_shape(operand, &mut |shape| {
                    match shape {
                        ScopedExpressionShape::Lambda => return true,
                        ScopedExpressionShape::RangeFold => has_range_fold = true,
                        ScopedExpressionShape::AlgebraicMatch => has_algebraic_match = true,
                        ScopedExpressionShape::Conditional => has_conditional = true,
                    }
                    false
                })
            });
            // A conditional with an untyped branch needs the scoped check
            // to reject mixed Integer and C branches.
            let has_untyped_conditional =
                has_conditional && (left_kind.is_none() || right_kind.is_none());
            // A let initializer or generic call argument can use an
            // Integer parameter even when the result is a package or a
            // machine word. Keep that binding through result inference.
            let needs_scope = !integer_bindings.is_empty()
                && [left, right].into_iter().any(|term| match term {
                    SyntaxTerm::Let { .. } => true,
                    SyntaxTerm::Call { name, .. } => click_functions
                        .get(name)
                        .is_some_and(|f| matches!(f.return_type, ClickType::Parameter(_))),
                    _ => false,
                });
            if !has_lambda
                && (!needs_scope || has_algebraic_match)
                && (!has_untyped_conditional || has_algebraic_match)
                && (!has_range_fold || has_algebraic_match)
                && (!check_operands || has_algebraic_match)
            {
                // The kind scan reads every match arm binding as an Integer,
                // having no schema; algebraic validation has typed each one
                // from its variant's field, so a match leaves the carrier
                // verdict to it and to typed elaboration.
                if has_algebraic_match {
                    return Ok(());
                }
                if left_kind == Some(true) || right_kind == Some(true) {
                    if left_kind.is_none() || right_kind.is_none() {
                        return Err(ClickError::new(format!(
                            "mathematical Integer expressions cannot be compared with C values in {context}"
                        )));
                    }
                    if *operator == ComparisonOperator::In {
                        return Err(ClickError::new(format!(
                            "mathematical Integer expressions do not support `in` comparisons in {context}"
                        )));
                    }
                    // Each side is typed, as a comparison's operands are:
                    // `to_integer(Step::Next(1))` converts no machine integer.
                    for side in [left, right] {
                        infer_scoped_spec_value_type(
                            side,
                            variables,
                            integer_bindings,
                            click_functions,
                            context,
                            true,
                        )?;
                    }
                    return Ok(());
                }
                return validate_comparison_expression_types(
                    left,
                    *operator,
                    right,
                    variables,
                    click_functions,
                    context,
                );
            }
            // A comparison supplies the contextual result type for a fold.
            // Infer both sides with the other side's Integer carrier as a
            // possible expected type.  The kind scan is only a hint for this
            // bidirectional pass; acceptance below is based on the complete
            // scoped expression inference.
            let left_type = infer_scoped_spec_value_type(
                left,
                variables,
                integer_bindings,
                click_functions,
                context,
                right_kind == Some(true),
            )?;
            let right_type = infer_scoped_spec_value_type(
                right,
                variables,
                integer_bindings,
                click_functions,
                context,
                left_kind == Some(true) || matches!(&left_type, SpecValueType::Integer),
            )?;
            let left_is_integer = matches!(&left_type, SpecValueType::Integer);
            let right_is_integer = matches!(&right_type, SpecValueType::Integer);
            if left_is_integer || right_is_integer {
                if !left_is_integer || !right_is_integer {
                    return Err(ClickError::new(format!(
                        "mathematical Integer expressions cannot be compared with C values in {context}"
                    )));
                }
                if *operator == ComparisonOperator::In {
                    return Err(ClickError::new(format!(
                        "mathematical Integer expressions do not support `in` comparisons in {context}"
                    )));
                }
                Ok(())
            } else if needs_scope {
                check_comparison_operands(left, left_type, *operator, right, right_type, context)
            } else {
                validate_comparison_expression_types_without_lambda(
                    left,
                    *operator,
                    right,
                    variables,
                    click_functions,
                    context,
                )
            }
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            validate_scoped_integer_proposition(
                left,
                variables,
                integer_bindings,
                click_functions,
                context,
                check_operands,
            )?;
            validate_scoped_integer_proposition(
                right,
                variables,
                integer_bindings,
                click_functions,
                context,
                check_operands,
            )
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::At {
            proposition: body, ..
        } => validate_scoped_integer_proposition(
            body,
            variables,
            integer_bindings,
            click_functions,
            context,
            check_operands,
        ),
        SyntaxProposition::ForAll {
            click_type,
            name,
            body,
            ..
        }
        | SyntaxProposition::Exists {
            click_type,
            name,
            body,
            ..
        } => {
            let previous_c = variables.remove(name);
            let previous_integer = integer_bindings.remove(name);
            match click_type {
                ClickType::Program(interface_type) => {
                    variables.insert(name.clone(), *interface_type);
                }
                ClickType::Integer => {
                    integer_bindings.insert(name.clone());
                }
                ClickType::Algebraic(_) => {
                    // The algebraic validation pass checks this body with a
                    // typed logical binding; this pass owns only C and
                    // Integer lexical carriers.
                    return Ok(());
                }
                _ => {
                    return Err(ClickError::new(
                        "this quantifier binder type is not supported",
                    ));
                }
            }
            let result = validate_scoped_integer_proposition(
                body,
                variables,
                integer_bindings,
                click_functions,
                context,
                check_operands,
            );
            variables.remove(name);
            integer_bindings.remove(name);
            if let Some(interface_type) = previous_c {
                variables.insert(name.clone(), interface_type);
            }
            if previous_integer {
                integer_bindings.insert(name.clone());
            }
            result
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            body,
            ..
        }
        | SyntaxProposition::RangeAny {
            start,
            end,
            item,
            body,
            ..
        } => {
            let start_type =
                infer_contract_expression_type(start, variables, click_functions, context)?;
            let end_type =
                infer_contract_expression_type(end, variables, click_functions, context)?;
            if let Some(predicate) = lambdas::range_predicate(proposition) {
                let actual = infer_scoped_spec_value_type(
                    predicate,
                    variables,
                    integer_bindings,
                    click_functions,
                    context,
                    false,
                )?;
                require_range_predicate_type(actual, range_item_type(start_type, end_type))?;
            }
            let previous_c = variables.insert(item.clone(), range_item_type(start_type, end_type));
            let previous_integer = integer_bindings.remove(item);
            let result = validate_scoped_integer_proposition(
                body,
                variables,
                integer_bindings,
                click_functions,
                context,
                check_operands,
            );
            variables.remove(item);
            if let Some(interface_type) = previous_c {
                variables.insert(item.clone(), interface_type);
            }
            if previous_integer {
                integer_bindings.insert(item.clone());
            }
            result
        }
        _ => validate_proposition_expression_types_one(
            proposition,
            variables,
            Some(integer_bindings),
            click_functions,
            context,
        ),
    }
}

// Some(true) has an Integer binding or explicit Integer type; Some(false)
// contains only contextual numerals. Numerals alone do not change the domain
// of an otherwise machine-valued comparison. None is outside this fragment.
fn integer_expression_kind(
    expression: &SyntaxTerm,
    integer_bindings: &BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    locals: &mut BinderSet,
) -> Option<bool> {
    if let Some(id) = expression.generated_binder() {
        return Some(integer_bindings.contains(&id) || locals.contains(&id));
    }

    if deep_literal_add_type(expression).is_some() {
        return Some(false);
    }
    match expression {
        SyntaxTerm::IntegerContext(_) => Some(true),

        SyntaxTerm::Apply { function, .. } => {
            if let SyntaxTerm::Binding(name) = function.as_ref()
                && let Some(ClickType::Function { result, .. }) =
                    callback_binding_type(name, click_functions)
            {
                return Some(*result == ClickType::Integer);
            }
            lambdas::application_result_type(function)
                .ok()
                .map(|result| result == ClickType::Integer)
        }
        SyntaxTerm::Let { value, .. } if matches!(value.as_ref(), SyntaxTerm::Lambda { .. }) => {
            lambdas::reduce_head(expression)
                .ok()
                .flatten()
                .and_then(|reduced| {
                    integer_expression_kind(&reduced, integer_bindings, click_functions, locals)
                })
        }

        SyntaxTerm::IntegerLiteral(_) => Some(false),
        SyntaxTerm::Call { name, arguments } if is_integer_truncation(name) => {
            (arguments.len() == 2).then_some(true)
        }
        SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
            (arguments.len() == 1).then_some(true)
        }
        SyntaxTerm::ResourceField(access) if access.click_type == Some(ClickType::Integer) => {
            Some(true)
        }
        SyntaxTerm::Call { name, arguments } => {
            let signature = click_functions.get(name)?;
            match &signature.return_type {
                ClickType::Integer => Some(true),
                // A direct T parameter can supply an Integer result. This is
                // only a context hint. The scoped pass still checks the
                // arguments and their common substitution.
                result @ ClickType::Parameter(_) => signature
                    .parameters
                    .iter()
                    .zip(arguments)
                    .any(|(parameter, argument)| {
                        parameter.click_type() == result
                            && integer_expression_kind(
                                argument,
                                integer_bindings,
                                click_functions,
                                locals,
                            ) == Some(true)
                    })
                    .then_some(true),
                _ => None,
            }
        }
        SyntaxTerm::Binding(name) => {
            (locals.contains(name) || integer_bindings.contains(name)).then_some(true)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => (locals.contains(name) || integer_bindings.contains(name)).then_some(true),
        SyntaxTerm::Negate(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => integer_expression_kind(inner, integer_bindings, click_functions, locals),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            let left = integer_expression_kind(left, integer_bindings, click_functions, locals)?;
            let right = integer_expression_kind(right, integer_bindings, click_functions, locals)?;
            Some(left || right)
        }
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            if let Some(step) = lambdas::range_fold_step(expression) {
                if let Ok(result) = lambdas::application_result_type(step) {
                    return Some(result == ClickType::Integer);
                }
                if let SyntaxTerm::Binding(name) = step
                    && let Some(ClickType::Function { result, .. }) =
                        callback_binding_type(name, click_functions)
                {
                    return Some(*result == ClickType::Integer);
                }
            }
            let start_kind =
                integer_expression_kind(start, integer_bindings, click_functions, locals);
            let end_kind = integer_expression_kind(end, integer_bindings, click_functions, locals);
            let initial_kind =
                integer_expression_kind(initial, integer_bindings, click_functions, locals);
            let integer_index = start_kind == Some(true) || end_kind == Some(true);

            // A mathematical index or initial value establishes the fold's
            // accumulator/item carriers.  For an otherwise untyped initial
            // literal, inspect the body with an Integer accumulator as a
            // candidate, but only accept that candidate when the body has an
            // independent Integer signal (for example `to_integer(k)`).
            let accumulator_is_integer = integer_index || initial_kind == Some(true);
            let mut body_locals = locals.clone();
            if accumulator_is_integer {
                body_locals.insert(accumulator.clone());
            }
            if integer_index {
                body_locals.insert(item.clone());
            }
            let body_kind =
                integer_expression_kind(body, integer_bindings, click_functions, &mut body_locals);
            if accumulator_is_integer {
                return if body_kind == Some(true) {
                    Some(true)
                } else {
                    None
                };
            }
            if contains_integer_expression_signal(body, integer_bindings, click_functions, locals) {
                let mut candidate_locals = locals.clone();
                candidate_locals.insert(accumulator.clone());
                let candidate_kind = integer_expression_kind(
                    body,
                    integer_bindings,
                    click_functions,
                    &mut candidate_locals,
                );
                return (candidate_kind == Some(true)).then_some(true);
            }
            Some(false)
        }
        SyntaxTerm::Let {
            name,
            click_type: Some(ClickType::Integer),
            value,
            body,
        } => {
            integer_expression_kind(value, integer_bindings, click_functions, locals)?;
            let inserted = locals.insert(name.clone());
            let body_kind =
                integer_expression_kind(body, integer_bindings, click_functions, locals);
            if inserted {
                locals.remove(name);
            }
            body_kind.map(|_| true)
        }
        // A `let` of a C value names that value in its body, which has its
        // own kind: under Integer arithmetic an observation such as
        // `to_integer(entry) + 1` is Integer although `entry` is not.
        SyntaxTerm::Let {
            name, value, body, ..
        } if integer_expression_kind(value, integer_bindings, click_functions, locals)
            != Some(true) =>
        {
            let shadowed = locals.remove(name);
            let body_kind =
                integer_expression_kind(body, integer_bindings, click_functions, locals);
            if shadowed {
                locals.insert(name.clone());
            }
            body_kind
        }
        // Like a match's arms: an Integer branch makes the conditional
        // Integer, and an unsuffixed numeral branch takes the other's type.
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => {
            let then_kind =
                integer_expression_kind(then_branch, integer_bindings, click_functions, locals)?;
            let else_kind =
                integer_expression_kind(else_branch, integer_bindings, click_functions, locals)?;
            Some(then_kind || else_kind)
        }
        SyntaxTerm::AlgebraicMatch { arms, .. } => {
            if arms.is_empty() {
                return None;
            }
            let mut result = None;
            let mut has_integer_arm = false;
            for arm in arms {
                // A direct arm binding is resolved against the constructor
                // schema by the algebraic validator.  Preserve the existing
                // Integer inference for that scoped binding while allowing
                // nested matches and calls to contribute their own type.
                // A tuple's components have the types of its type
                // arguments, which this pass does not read: a binding of
                // one has no kind here (`design/tuples.md`).
                let tuple_arm = crate::surface::tuples::arity(&arm.type_name).is_some();
                let mut inserted_bindings = Vec::new();
                for binding in arm.bindings.iter().filter(|_| !tuple_arm) {
                    if locals.insert(binding.clone()) {
                        inserted_bindings.push(binding);
                    }
                }
                let arm_kind =
                    integer_expression_kind(&arm.body, integer_bindings, click_functions, locals);
                for binding in inserted_bindings {
                    locals.remove(binding);
                }
                match arm_kind {
                    Some(true) => {
                        has_integer_arm = true;
                        result = Some(true);
                    }
                    // An unsuffixed numeral is deliberately neutral here:
                    // it can inherit the result carrier of another arm, but
                    // it must not make an otherwise C-valued match Integer.
                    Some(false) if !has_integer_arm => {}
                    Some(false) => {}
                    None => return None,
                }
            }
            result.or(Some(has_integer_arm))
        }
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ScopedExpressionShape {
    Lambda,
    RangeFold,
    AlgebraicMatch,
    Conditional,
}

fn contains_scoped_expression_shape(expression: &SyntaxTerm, shape: ScopedExpressionShape) -> bool {
    any_scoped_shape(expression, &mut |found| found == shape)
}

fn any_scoped_shape(
    expression: &SyntaxTerm,
    visit: &mut impl FnMut(ScopedExpressionShape) -> bool,
) -> bool {
    if deep_literal_add_type(expression).is_some() {
        return false;
    }
    let shape = match expression {
        SyntaxTerm::ResourceCount(_) => return false,
        SyntaxTerm::Lambda { .. } | SyntaxTerm::Apply { .. } => Some(ScopedExpressionShape::Lambda),
        SyntaxTerm::AlgebraicMatch { .. } => Some(ScopedExpressionShape::AlgebraicMatch),
        SyntaxTerm::RangeFold { .. } => Some(ScopedExpressionShape::RangeFold),
        SyntaxTerm::If { .. } => Some(ScopedExpressionShape::Conditional),
        _ => None,
    };
    shape.is_some_and(&mut *visit)
        || AnalysisInput::Term(expression).any_child(
            |child| matches!(child, AnalysisInput::Term(term) if any_scoped_shape(term, visit)),
        )
}

fn contains_integer_expression_signal(
    expression: &SyntaxTerm,
    integer_bindings: &BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    locals: &BinderSet,
) -> bool {
    integer_signal(expression, locals, &|term| {
        if let Some(id) = term.generated_binder() {
            return integer_bindings.contains(&id);
        }
        match term {
            SyntaxTerm::Call { name, .. } => click_functions
                .get(name)
                .is_some_and(|function| function.return_type == ClickType::Integer),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => integer_bindings.contains(name),
            _ => false,
        }
    })
}

/// Look for independent Integer evidence in a fold step before assigning
/// the accumulator its type. Declaration expansion has the signature
/// index and lexical scope, validation the checked names and functions.
pub(super) fn integer_signal(
    expression: &SyntaxTerm,
    locals: &BinderSet,
    known: &impl Fn(&SyntaxTerm) -> bool,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    let signal = |term| integer_signal(term, locals, known);
    if let Some(id) = expression.generated_binder() {
        return locals.contains(&id) || known(expression);
    }

    match expression {
        SyntaxTerm::IntegerContext(_) => true,

        SyntaxTerm::Apply { function, .. } => {
            lambdas::application_result_type(function) == Ok(ClickType::Integer)
        }
        SyntaxTerm::Call { name, arguments } if is_integer_truncation(name) => arguments.len() == 2,
        SyntaxTerm::Call { name, arguments } if name == "to_integer" => arguments.len() == 1,
        SyntaxTerm::ResourceField(access) if access.click_type == Some(ClickType::Integer) => true,
        SyntaxTerm::Call { .. } => known(expression),
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => locals.contains(name) || known(expression),
        SyntaxTerm::Negate(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => signal(inner),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => signal(left) || signal(right),
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            body,
            accumulator,
            item,
        } => {
            let mut body_locals = locals.clone();
            if signal(start) || signal(end) {
                body_locals.insert(accumulator.clone());
                body_locals.insert(item.clone());
            }
            signal(initial) || integer_signal(body, &body_locals, known)
        }
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            let value_signal = signal(value);
            let mut body_locals = locals.clone();
            if *click_type == Some(ClickType::Integer) {
                body_locals.insert(name.clone());
            }
            value_signal || integer_signal(body, &body_locals, known)
        }
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => signal(then_branch) || signal(else_branch),
        SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| signal(&arm.body)),
        _ => false,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SpecValueType {
    Proposition,
    Function(ClickType),
    Scalar(Option<InterfaceType>),
    Integer,
    Sequence(Option<InterfaceType>),
    Algebraic(AlgebraicTypeApplication),
}

fn require_proposition_value_type(actual: SpecValueType) -> Result<(), ClickError> {
    if matches!(
        actual,
        SpecValueType::Proposition | SpecValueType::Scalar(Some(InterfaceType::Bool))
    ) {
        Ok(())
    } else {
        Err(ClickError::new(format!(
            "a proposition application expects Prop or Bool, got {}",
            describe_spec_value_type(&actual)
        )))
    }
}

fn require_range_predicate_type(
    actual: SpecValueType,
    item_type: InterfaceType,
) -> Result<(), ClickError> {
    let expected = ClickType::Function {
        parameters: vec![ClickType::Program(item_type)],
        result: Box::new(ClickType::Proposition),
    };
    if actual == SpecValueType::Function(expected.clone()) {
        Ok(())
    } else {
        Err(ClickError::new(format!(
            "range predicate expects {}, got {}",
            describe_click_type(&expected),
            describe_spec_value_type(&actual)
        )))
    }
}

fn spec_value_matches_click_type(actual: &SpecValueType, expected: &ClickType) -> bool {
    match (actual, expected) {
        (SpecValueType::Proposition, ClickType::Proposition) => true,
        (SpecValueType::Function(actual), expected @ ClickType::Function { .. }) => {
            actual == expected
        }
        (
            SpecValueType::Scalar(Some(InterfaceType::Parameter(actual))),
            ClickType::Parameter(name),
        ) => actual.name() == name,
        (SpecValueType::Scalar(None), ClickType::Program(_)) => true,
        (SpecValueType::Scalar(Some(actual)), ClickType::Program(expected)) => {
            click_types_compatible(*actual, *expected)
        }
        (SpecValueType::Integer, ClickType::Integer) => true,
        (SpecValueType::Algebraic(_), ClickType::Algebraic(expected)) => {
            actual == &scalar_application(expected.clone())
        }
        _ => false,
    }
}

/// The type of `value` at a position of the 8- or 16-bit type `expected`
/// (decision G2): arithmetic `+ - * & | ^ ~` over operands of that type, or
/// unsuffixed literals, is that type's operator, so its value has the type
/// rather than C's promoted `int32`. `None` when `value` is not such
/// arithmetic. Each spine node is visited once.
pub(super) fn narrow_arithmetic_value_type(
    value: &SyntaxTerm,
    expected: &ClickType,
    position: &str,
    infer: &mut dyn FnMut(&SyntaxTerm) -> Result<SpecValueType, ClickError>,
) -> Result<Option<SpecValueType>, ClickError> {
    let ClickType::Program(ty) = expected else {
        return Ok(None);
    };
    if !machine_context::is_narrow(*ty) || !parser::is_narrow_arithmetic(value) {
        return Ok(None);
    }
    for leaf in machine_context::operands(*ty, value) {
        if matches!(leaf, SyntaxTerm::IntegerLiteral(_)) {
            continue;
        }
        match infer(leaf)? {
            SpecValueType::Scalar(Some(actual)) if actual == *ty => {}
            SpecValueType::Scalar(Some(actual))
                if !actual.is_thin_pointer()
                    && !matches!(
                        actual,
                        InterfaceType::Float32 | InterfaceType::Float64 | InterfaceType::Bool
                    ) =>
            {
                return Err(ClickError::new(parser::mixed_narrow_arithmetic_message(
                    position,
                    &describe_interface_type(*ty),
                    &diagnostics::describe_contract_expression(leaf),
                    &describe_interface_type(actual),
                )));
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(SpecValueType::Scalar(Some(*ty))))
}

pub(super) fn describe_spec_value_type(value_type: &SpecValueType) -> String {
    match value_type {
        SpecValueType::Proposition => "Prop".into(),
        SpecValueType::Function(ty) => describe_click_type(ty),
        SpecValueType::Scalar(Some(interface_type)) => describe_interface_type(*interface_type),
        SpecValueType::Scalar(None) => "a C value".to_string(),
        SpecValueType::Integer => "Integer".to_string(),
        SpecValueType::Sequence(_) => "a sequence".to_string(),
        SpecValueType::Algebraic(application) => {
            describe_click_type(&ClickType::Algebraic(application.clone()))
        }
    }
}

/// Infer a specification expression while retaining the lexical mathematical
/// Integer bindings.  The ordinary C inference intentionally has no place to
/// record those bindings, so using it for a fold body would turn `acc` and
/// `k` into unrelated C locals and lose the fold's carrier.  This helper is
/// deliberately bidirectional only at explicit Integer contexts: an
/// unsuffixed literal can inherit that context, while an existing C binding
/// remains a C value and is rejected when it is mixed with Integer arithmetic.
/// Bind callback signatures by name without copying the declaration environment.
pub(super) fn with_function_parameter_types<T>(
    parameters: &[FunctionParameter],
    functions: &mut BinderMap<ClickFunctionType>,
    check: impl FnOnce(&BinderMap<ClickFunctionType>) -> Result<T, ClickError>,
) -> Result<T, ClickError> {
    let mut shadowed = Vec::new();
    for parameter in parameters {
        if let ClickType::Function { parameters, result } = parameter.click_type() {
            let supported = |ty: &ClickType| {
                *ty == ClickType::Integer
                    || ty
                        .interface_type()
                        .is_some_and(InterfaceType::is_c_arithmetic)
            };
            if parameters.iter().any(|ty| !supported(ty))
                || (!supported(result) && **result != ClickType::Proposition)
            {
                return Err(ClickError::new(
                    "callback signatures require scalar or Integer parameters and a scalar, Integer, or Prop result",
                ));
            }
            let ty = ClickFunctionType {
                value_parameter: true,
                type_parameters: Vec::new(),
                type_bounds: Default::default(),
                return_type: *result.clone(),
                parameters: parameters
                    .iter()
                    .map(|ty| ClickFunctionParameterType {
                        click_type: ty.clone(),
                    })
                    .collect(),
            };
            shadowed.push((
                parameter.name().to_string(),
                functions.insert(parameter.name().to_string(), ty),
            ));
        }
    }
    let result = check(functions);
    for (name, previous) in shadowed.into_iter().rev() {
        if let Some(previous) = previous {
            functions.insert(name, previous);
        } else {
            functions.remove(&name);
        }
    }
    result
}

fn callback_binding<'a>(
    name: &(impl binders::BinderKey + ?Sized),
    functions: &'a BinderMap<ClickFunctionType>,
) -> Option<&'a ClickFunctionType> {
    functions
        .get(name)
        .filter(|function| function.value_parameter)
}

pub(super) fn callback_binding_type(
    name: &(impl binders::BinderKey + ?Sized),
    functions: &BinderMap<ClickFunctionType>,
) -> Option<ClickType> {
    let function = callback_binding(name, functions)?;
    Some(ClickType::Function {
        parameters: function
            .parameters
            .iter()
            .map(|parameter| parameter.click_type().clone())
            .collect(),
        result: Box::new(function.return_type.clone()),
    })
}

pub(super) fn infer_scoped_spec_value_type(
    expression: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    integer_bindings: &BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
    expected_integer: bool,
) -> Result<SpecValueType, ClickError> {
    ScopedSpecTypes {
        variables,
        integer_bindings,
        click_functions,
        context,
    }
    .infer(expression, expected_integer)
}

pub(super) fn infer_scoped_range_fold_bindings(
    expression: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    integer_bindings: &BinderSet,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
    expected_integer: bool,
) -> Result<(ClickType, ClickType), ClickError> {
    ScopedSpecTypes {
        variables,
        integer_bindings,
        click_functions,
        context,
    }
    .range_fold_bindings(expression, expected_integer)
}

struct ScopedSpecTypes<'a> {
    variables: &'a BinderMap<InterfaceType>,
    integer_bindings: &'a BinderSet,
    click_functions: &'a BinderMap<ClickFunctionType>,
    context: &'a str,
}

impl ScopedSpecTypes<'_> {
    fn body_bindings(&self, body: &SyntaxTerm) -> (BinderMap<InterfaceType>, BinderSet) {
        selected_scalar_scope(self.variables, self.integer_bindings, |names| {
            collect_contract_expression_referenced_bindings(body, names);
        })
    }

    fn infer(
        &self,
        expression: &SyntaxTerm,
        expected_integer: bool,
    ) -> Result<SpecValueType, ClickError> {
        let Self {
            variables,
            integer_bindings,
            click_functions,
            context,
        } = *self;
        if let Some(id) = expression.generated_binder() {
            if integer_bindings.contains(&id) {
                return Ok(SpecValueType::Integer);
            }
            if let Some(ty) = callback_binding_type(&id, click_functions) {
                return Ok(SpecValueType::Function(ty));
            }
            return Ok(SpecValueType::Scalar(variables.get(&id).copied()));
        }

        if let SyntaxTerm::Binding(name) = expression
            && !variables.contains_key(name)
            && !integer_bindings.contains(name)
            && let Some(ty) = callback_binding_type(name, click_functions)
        {
            return Ok(SpecValueType::Function(ty));
        }
        match expression {
            // The declaration validator checks the operands. Preserve
            // the parameter for a typed binding and its uses in the body.
            SyntaxTerm::MachineContext(ty @ InterfaceType::Parameter(_), _) => {
                Ok(SpecValueType::Scalar(Some(*ty)))
            }
            SyntaxTerm::MachineContext(ty, value) => {
                machine_context::check(*ty, value, |operand| {
                    let actual = self
                        .infer(operand, false)
                        .map_err(|error| error.message().to_owned())?;
                    Ok(match actual {
                        SpecValueType::Scalar(ty) => ty.map(ClickType::Program),
                        SpecValueType::Integer => Some(ClickType::Integer),
                        other => {
                            return Err(format!(
                                "a machine type context requires a machine integer, got {}",
                                describe_spec_value_type(&other)
                            ));
                        }
                    })
                })
                .map_err(ClickError::new)?;
                Ok(SpecValueType::Scalar(Some(*ty)))
            }
            SyntaxTerm::IntegerContext(value) => {
                let actual = self.infer(value, true)?;
                if actual != SpecValueType::Integer {
                    return Err(ClickError::new(
                        "Integer context requires an Integer expression",
                    ));
                }
                Ok(SpecValueType::Integer)
            }

            SyntaxTerm::Proposition(proposition) => {
                validate_scoped_proposition_expression_types(
                    proposition,
                    variables,
                    integer_bindings,
                    click_functions,
                    context,
                    true,
                )?;
                Ok(SpecValueType::Proposition)
            }
            SyntaxTerm::Lambda {
                parameters,
                result,
                body,
            } => {
                validate_lambda_value(
                    parameters,
                    result,
                    body,
                    variables,
                    integer_bindings,
                    click_functions,
                    context,
                )?;
                Ok(SpecValueType::Function(lambdas::signature(
                    parameters, result,
                )))
            }
            SyntaxTerm::Apply {
                function,
                arguments,
            } => {
                crate::instrumentation::record_deterministic_work(1 + arguments.len());
                if matches!(function.as_ref(), SyntaxTerm::Lambda { .. }) {
                    self.infer(function, false)?;
                }
                if !matches!(function.as_ref(), SyntaxTerm::Lambda { .. }) {
                    let actual = self.infer(function, false)?;
                    let SpecValueType::Function(ClickType::Function { parameters, result }) =
                        actual
                    else {
                        return Err(ClickError::new(
                            "application expects a specification lambda value",
                        ));
                    };
                    lambdas::check_arity(parameters.len(), arguments.len())
                        .map_err(ClickError::new)?;
                    for (expected, argument) in parameters.iter().zip(arguments) {
                        let actual = self.infer(argument, *expected == ClickType::Integer)?;
                        if !spec_value_matches_click_type(&actual, expected) {
                            return Err(ClickError::new(format!(
                                "lambda argument expects {}, got {}",
                                describe_click_type(expected),
                                describe_spec_value_type(&actual)
                            )));
                        }
                    }
                    return Ok(match *result {
                        ClickType::Integer => SpecValueType::Integer,
                        ClickType::Proposition => SpecValueType::Proposition,
                        ClickType::Program(ty) => SpecValueType::Scalar(Some(ty)),
                        _ => return Err(ClickError::new("unsupported callback result")),
                    });
                }
                let applied = lambdas::reduce_head(expression)
                    .map_err(ClickError::new)?
                    .expect("an application reduces");
                self.infer(&applied, expected_integer)
            }

            SyntaxTerm::ResourceField(access) if access.click_type == Some(ClickType::Integer) => {
                Ok(SpecValueType::Integer)
            }
            // Integer observations and contextual numerals in the arms
            // give the match an exact result. The schema-aware validator
            // checks each observation in its arm's own scope.
            SyntaxTerm::AlgebraicMatch { .. }
                if expected_integer
                    && integer_expression_kind(
                        expression,
                        integer_bindings,
                        click_functions,
                        &mut BinderSet::new(),
                    )
                    .is_some() =>
            {
                Ok(SpecValueType::Integer)
            }
            SyntaxTerm::IntegerLiteral(_) if expected_integer => Ok(SpecValueType::Integer),
            SyntaxTerm::Binding(name) if integer_bindings.contains(name) => {
                Ok(SpecValueType::Integer)
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if integer_bindings.contains(name) => Ok(SpecValueType::Integer),
            SyntaxTerm::Negate(inner) => {
                if !expected_integer && matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)) {
                    // Type the signed literal as a whole: INT32_MIN's positive
                    // magnitude alone needs int64, but its negation is int32.
                    return infer_contract_expression_type(
                        expression,
                        variables,
                        click_functions,
                        context,
                    )
                    .map(SpecValueType::Scalar);
                }
                let inner = self.infer(inner, expected_integer)?;
                match inner {
                    SpecValueType::Integer => Ok(SpecValueType::Integer),
                    SpecValueType::Scalar(ty) => {
                        Ok(SpecValueType::Scalar(arithmetic_result_type(ty, ty)))
                    }
                    other => Err(ClickError::new(format!(
                        "negation expects a scalar or Integer in {context}, got {}",
                        describe_spec_value_type(&other)
                    ))),
                }
            }
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                if expected_integer {
                    return self.infer_integer_calculation(expression);
                }
                let (left, right) = self.arithmetic_operands(left, right, false)?;
                Ok(Self::arithmetic_result(expression, &left, &right))
            }
            SyntaxTerm::Divide(left, right) => {
                let (left, right) = self.arithmetic_operands(left, right, expected_integer)?;
                if matches!(&left, SpecValueType::Integer)
                    || matches!(&right, SpecValueType::Integer)
                {
                    return Err(ClickError::new(format!(
                        "division is not supported for mathematical Integer expressions in {context}"
                    )));
                }
                Ok(SpecValueType::Scalar(arithmetic_result_type(
                    scoped_scalar_type(&left),
                    scoped_scalar_type(&right),
                )))
            }
            SyntaxTerm::Remainder(left, right)
            | SyntaxTerm::BitwiseAnd(left, right)
            | SyntaxTerm::BitwiseOr(left, right)
            | SyntaxTerm::BitwiseXor(left, right)
            | SyntaxTerm::ShiftLeft(left, right)
            | SyntaxTerm::RustShiftLeft(left, right)
            | SyntaxTerm::ShiftRight(left, right)
            | SyntaxTerm::RustShiftRight(left, right) => {
                let (left, right) = self.arithmetic_operands(left, right, false)?;
                if matches!(&left, SpecValueType::Integer)
                    || matches!(&right, SpecValueType::Integer)
                {
                    return Err(ClickError::new(format!(
                        "C bitwise or remainder operators cannot be applied to mathematical Integer expressions in {context}"
                    )));
                }
                if matches!(
                    expression,
                    SyntaxTerm::RustShiftLeft(..) | SyntaxTerm::RustShiftRight(..)
                ) {
                    return Ok(left);
                }
                if matches!(
                    expression,
                    SyntaxTerm::ShiftLeft(..) | SyntaxTerm::ShiftRight(..)
                ) {
                    return Ok(SpecValueType::Scalar(contract_shift_result_type(
                        scoped_scalar_type(&left),
                        scoped_scalar_type(&right),
                        false,
                    )));
                }
                Ok(SpecValueType::Scalar(arithmetic_result_type(
                    scoped_scalar_type(&left),
                    scoped_scalar_type(&right),
                )))
            }
            SyntaxTerm::BitwiseNot(inner) => {
                let inner = self.infer(inner, false)?;
                if matches!(
                    &inner,
                    SpecValueType::Function(_) | SpecValueType::Proposition
                ) {
                    return Err(ClickError::new(
                        "specification functions cannot be bitwise operands",
                    ));
                }
                if matches!(&inner, SpecValueType::Integer) {
                    return Err(ClickError::new(format!(
                        "C bitwise operators cannot be applied to mathematical Integer expressions in {context}"
                    )));
                }
                Ok(SpecValueType::Scalar(
                    scoped_scalar_type(&inner)
                        .filter(|interface_type| interface_type.is_c_integer())
                        .map(|interface_type| {
                            scalar_arithmetic_result_type(interface_type, interface_type)
                        }),
                ))
            }
            SyntaxTerm::Index(base, index) => {
                let _ = self.infer(index, false)?;
                let base = self.infer(base, false)?;
                if matches!(&base, SpecValueType::Integer) {
                    return Err(ClickError::new(format!(
                        "mathematical Integer expressions cannot be indexed in {context}"
                    )));
                }
                Ok(SpecValueType::Scalar(
                    scoped_scalar_type(&base).and_then(InterfaceType::pointee_type),
                ))
            }
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                let then_type = self.infer(then_branch, expected_integer)?;
                let else_type = self.infer(else_branch, expected_integer)?;
                if matches!(&then_type, SpecValueType::Integer)
                    || matches!(&else_type, SpecValueType::Integer)
                {
                    if (then_type == SpecValueType::Integer || is_literal_expression(then_branch))
                        && (else_type == SpecValueType::Integer
                            || is_literal_expression(else_branch))
                    {
                        Ok(SpecValueType::Integer)
                    } else {
                        Err(ClickError::new(format!(
                            "conditional branches mix mathematical Integer and C values in {context}"
                        )))
                    }
                } else if then_type == else_type {
                    Ok(then_type)
                } else {
                    Ok(SpecValueType::Scalar(arithmetic_result_type(
                        scoped_scalar_type(&then_type),
                        scoped_scalar_type(&else_type),
                    )))
                }
            }
            SyntaxTerm::RangeFold { .. } => self.range_fold_type(expression, expected_integer),
            SyntaxTerm::Let { .. } => self.infer_let_chain(expression, expected_integer),
            SyntaxTerm::Call { name, arguments } if is_integer_truncation(name) => {
                let (left, right) =
                    integer_truncation_arguments(name, arguments).map_err(ClickError::new)?;
                for argument in [left, right] {
                    if self.infer(argument, true)? != SpecValueType::Integer {
                        return Err(ClickError::new(format!(
                            "{name} expects two Integer arguments"
                        )));
                    }
                }
                Ok(SpecValueType::Integer)
            }
            SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
                let argument =
                    integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
                let argument_type = self.infer(argument, false)?;
                match argument_type {
                    SpecValueType::Algebraic(application)
                        if can_observe_algebraic_integer(&application) =>
                    {
                        Ok(SpecValueType::Integer)
                    }
                    SpecValueType::Scalar(interface_type) => {
                        if let Some(interface_type) = interface_type
                            && !can_check_integer_at_instantiation(interface_type)
                        {
                            return Err(ClickError::new(
                                "to_integer expects a signed or unsigned machine integer",
                            ));
                        }
                        Ok(SpecValueType::Integer)
                    }
                    // An Integer is its own exact value.
                    SpecValueType::Integer => Ok(SpecValueType::Integer),
                    other => Err(ClickError::new(format!(
                        "to_integer expects a machine integer or Nat, got {} in {context}",
                        describe_spec_value_type(&other)
                    ))),
                }
            }
            SyntaxTerm::Call { name, arguments } if name == "to_nat" => {
                let argument =
                    integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
                validate_to_nat_argument_type(argument, variables, click_functions, context)?;
                Ok(SpecValueType::Algebraic(
                    AlgebraicTypeApplication::concrete("Nat"),
                ))
            }
            SyntaxTerm::Call { name, arguments } => {
                let Some(function) = click_functions.get(name) else {
                    return Ok(SpecValueType::Scalar(infer_contract_expression_type(
                        expression,
                        variables,
                        click_functions,
                        context,
                    )?));
                };
                // Keep the result's actual type for arithmetic around a
                // generic call. This pass can lack algebraic evidence, so
                // only resolve a direct result parameter from known inputs.
                let mut instance =
                    matches!(function.return_type, ClickType::Parameter(_)).then(Vec::new);
                for (index, (parameter, argument)) in
                    function.parameters.iter().zip(arguments).enumerate()
                {
                    let expected = parameter.click_type();
                    if integer_inference::deferred_numeral(expected, argument).is_some() {
                        if let Some(actuals) = &mut instance {
                            actuals.push(None);
                        }
                        continue;
                    }
                    let actual = self.infer(argument, matches!(expected, ClickType::Integer))?;
                    if let Some(actuals) = &mut instance {
                        actuals.push(scalar_inference_argument(actual.clone()));
                    }
                    if matches!(expected, ClickType::Function { .. }) {
                        if !spec_value_matches_click_type(&actual, expected) {
                            return Err(ClickError::new(format!(
                                "function `{name}` callback expects {}, got {}",
                                describe_click_type(expected),
                                describe_spec_value_type(&actual)
                            )));
                        }
                        continue;
                    }
                    if matches!(
                        &actual,
                        SpecValueType::Function(_) | SpecValueType::Proposition
                    ) {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects {}, got a specification function in {context}",
                            describe_click_type(expected)
                        )));
                    }
                    match expected {
                        ClickType::Integer if !matches!(&actual, SpecValueType::Integer) => {
                            return Err(ClickError::new(format!(
                                "function `{name}` argument {index} expects Integer in {context}"
                            )));
                        }
                        // The C null pointer constant types as any pointer
                        // parameter, in a pure function exactly as in a resource
                        // argument.
                        ClickType::Program(expected)
                            if crate::surface::lowering::argument_is_null_pointer_constant(
                                argument, *expected,
                            ) => {}
                        ClickType::Program(expected) => {
                            if matches!(&actual, SpecValueType::Integer) {
                                return Err(ClickError::new(format!(
                                    "function `{name}` argument {index} expects {}, got Integer in {context}",
                                    describe_interface_type(*expected)
                                )));
                            }
                            if let SpecValueType::Scalar(Some(actual)) = &actual
                                && !click_argument_types_compatible(*actual, *expected)
                            {
                                return Err(ClickError::new(format!(
                                    "function `{name}` argument {index} expects {}, got {} in {context}",
                                    describe_interface_type(*expected),
                                    describe_interface_type(*actual)
                                )));
                            }
                        }
                        _ => {}
                    }
                }
                // A generic pointer or slice result, `T*` or `Slice<T>`, such as
                // `slice::as_ptr`'s, has its type at the call's instance.
                if !function.type_parameters.is_empty()
                    && matches!(
                        function.return_type,
                        ClickType::Program(
                            InterfaceType::Pointer(interned!(InterfaceType::Parameter(_)))
                                | InterfaceType::Pointer(interned!(InterfaceType::Slice(
                                    interned!(InterfaceType::Parameter(_))
                                )))
                        )
                    )
                {
                    return infer_spec_value_type(expression, variables, click_functions, context);
                }
                if let (Some(actuals), ClickType::Parameter(binder)) =
                    (instance, &function.return_type)
                    && let Ok(substitution) = generics::infer_type_substitution(
                        "function",
                        name,
                        &function.type_parameters,
                        function.parameters.iter().map(|p| p.click_type()),
                        arguments,
                        actuals,
                    )
                    && let Some(result) = substitution.get(binder)
                {
                    return instantiated_result_type(result);
                }
                function_result_type(&function.return_type)
            }
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.infer(inner, expected_integer),
            _ => infer_spec_value_type(expression, variables, click_functions, context),
        }
    }

    // Project the free names once for the whole chain. Each initializer
    // reads the current scope before its own binder shadows an earlier one.
    fn infer_let_chain(
        &self,
        mut expression: &SyntaxTerm,
        expected_integer: bool,
    ) -> Result<SpecValueType, ClickError> {
        let context = self.context;
        let (mut body_variables, mut body_integer_bindings) = self.body_bindings(expression);
        loop {
            let scope = ScopedSpecTypes {
                variables: &body_variables,
                integer_bindings: &body_integer_bindings,
                ..*self
            };
            let SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } = expression
            else {
                return scope.infer(expression, expected_integer);
            };
            crate::instrumentation::record_deterministic_work(1);
            let value_expected_integer = match click_type {
                Some(ClickType::Integer) => true,
                Some(_) => false,
                None => expected_integer,
            };
            let mut value_type = scope.infer(value, value_expected_integer)?;
            if let Some(expected) = click_type
                && !spec_value_matches_click_type(&value_type, expected)
                && let Some(narrow) = narrow_arithmetic_value_type(
                    value,
                    expected,
                    &format!("`let {name}`"),
                    &mut |leaf| scope.infer(leaf, false),
                )?
            {
                value_type = narrow;
            }
            if let Some(expected) = click_type
                && !spec_value_matches_click_type(&value_type, expected)
            {
                return Err(ClickError::new(format!(
                    "let binding `{name}` expects {}, got {} in {context}",
                    describe_click_type(expected),
                    describe_spec_value_type(&value_type)
                )));
            }

            if matches!(
                value_type,
                SpecValueType::Function(_) | SpecValueType::Proposition
            ) {
                let replacements = BTreeMap::from([(name.clone(), value.as_ref().clone())]);
                let reduced =
                    crate::surface::lowering::substitute_contract_expression(body, &replacements)
                        .map_err(ClickError::new)?;
                return scope.infer(&reduced, expected_integer);
            }
            body_variables.remove(name);
            body_integer_bindings.remove(name);
            match (&value_type, click_type) {
                (SpecValueType::Integer, _) | (_, Some(ClickType::Integer)) => {
                    body_integer_bindings.insert(name.clone());
                }
                (SpecValueType::Scalar(Some(interface_type)), _) => {
                    body_variables.insert(name.clone(), *interface_type);
                }
                _ => {}
            }
            expression = body;
        }
    }

    fn arithmetic_result(
        expression: &SyntaxTerm,
        left: &SpecValueType,
        right: &SpecValueType,
    ) -> SpecValueType {
        if matches!(
            (left, right),
            (SpecValueType::Integer, SpecValueType::Integer)
        ) {
            return SpecValueType::Integer;
        }
        SpecValueType::Scalar(binary_result_type(
            expression,
            scoped_scalar_type(left),
            scoped_scalar_type(right),
        ))
    }

    // Within an Integer calculation every leaf already has its context.
    // Check it once. Keep the operator order, including the distinction
    // between a native pointer offset and a difference.
    fn infer_integer_calculation(
        &self,
        expression: &SyntaxTerm,
    ) -> Result<SpecValueType, ClickError> {
        use integer_inference::Part;
        let mut types = Vec::new();
        for part in integer_inference::calculation(expression, None) {
            match part {
                Part::Operand(leaf) => types.push(self.infer(leaf, true)?),
                Part::Binary(term) => {
                    let right = types.pop().expect("right operand precedes its operator");
                    let left = types.pop().expect("left operand precedes its operator");
                    self.check_arithmetic_pair(&left, &right)?;
                    types.push(Self::arithmetic_result(term, &left, &right));
                }
            }
        }
        Ok(types.pop().expect("a calculation has one result"))
    }

    fn arithmetic_operands(
        &self,
        left: &SyntaxTerm,
        right: &SyntaxTerm,
        expected_integer: bool,
    ) -> Result<(SpecValueType, SpecValueType), ClickError> {
        let mut left_type = self.infer(left, expected_integer)?;
        let mut right_type = self.infer(right, expected_integer)?;
        if !expected_integer {
            if matches!(left_type, SpecValueType::Integer)
                && !matches!(right_type, SpecValueType::Integer)
            {
                right_type = self.infer(right, true)?;
            } else if matches!(right_type, SpecValueType::Integer)
                && !matches!(left_type, SpecValueType::Integer)
            {
                left_type = self.infer(left, true)?;
            }
        }
        self.check_arithmetic_pair(&left_type, &right_type)?;
        Ok((left_type, right_type))
    }

    fn check_arithmetic_pair(
        &self,
        left_type: &SpecValueType,
        right_type: &SpecValueType,
    ) -> Result<(), ClickError> {
        let context = self.context;
        if matches!(left_type, SpecValueType::Integer)
            != matches!(right_type, SpecValueType::Integer)
        {
            return Err(ClickError::new(format!(
                "mathematical Integer arithmetic cannot mix with C values in {context}"
            )));
        }
        if matches!(
            left_type,
            SpecValueType::Function(_) | SpecValueType::Proposition
        ) || matches!(
            right_type,
            SpecValueType::Function(_) | SpecValueType::Proposition
        ) {
            return Err(ClickError::new(format!(
                "specification functions cannot be arithmetic operands in {context}"
            )));
        }
        Ok(())
    }

    fn range_fold_bindings(
        &self,
        expression: &SyntaxTerm,
        expected_integer: bool,
    ) -> Result<(ClickType, ClickType), ClickError> {
        let context = self.context;
        let SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } = expression
        else {
            unreachable!()
        };
        let start_type = self.infer(start, false)?;
        let end_type = self.infer(end, false)?;
        // A range with a `uint64` endpoint ranges over `uint64` values. The
        // other endpoint is a `uint64` too, or a literal, which is that number.
        let uint64_index = {
            let uint64 = |ty: &SpecValueType| {
                matches!(ty, SpecValueType::Scalar(Some(InterfaceType::UInt64(_))))
            };
            let literal = |expression: &SyntaxTerm| {
                matches!(
                    contract_expression_as_program_expression(expression),
                    Some(ProgramExpression::Value(value))
                        if value.int32_word().and_then(|word| word.word32_constant()).is_some_and(|value| value <= i32::MAX as u32)
                )
            };
            (uint64(&start_type) && (uint64(&end_type) || literal(end)))
                || (uint64(&end_type) && literal(start))
        };
        let integer_index = match (&start_type, &end_type) {
            (SpecValueType::Integer, SpecValueType::Integer) => true,
            (SpecValueType::Integer, _) | (_, SpecValueType::Integer) => {
                return Err(ClickError::new(format!(
                    "range fold bounds cannot mix mathematical Integer and C values in {context}"
                )));
            }
            (SpecValueType::Scalar(Some(start)), SpecValueType::Scalar(Some(end)))
                if (*start != InterfaceType::Int32 || *end != InterfaceType::Int32)
                    && !uint64_index =>
            {
                return Err(ClickError::new(format!(
                    "range fold bounds must both be int32 or both be uint64 in {context}"
                )));
            }
            _ => false,
        };

        // Fold bindings are needed before the body is expanded. Keep the
        // application errors that expanding a written lambda would give,
        // then use the same signature for inference and the fold check.
        let step_type = if let Some(step) = lambdas::range_fold_step(expression) {
            if let SyntaxTerm::Lambda { parameters, .. } = step {
                lambdas::check_arity(parameters.len(), 2).map_err(ClickError::new)?;
            }
            let SpecValueType::Function(ty) = self.infer(step, false)? else {
                return Err(ClickError::new(
                    "application expects a specification lambda value",
                ));
            };
            Some(ty)
        } else {
            None
        };
        let step_integer = matches!(&step_type, Some(ClickType::Function { result, .. }) if **result == ClickType::Integer);
        let initial_type =
            self.infer(initial, expected_integer || integer_index || step_integer)?;
        // Fold binders are represented as ordinary parser variables until this
        // scoped pass assigns their carriers.  Seed the signal walk with the
        // binders that are already known to be mathematical so an expression
        // such as `acc + to_integer(k)` can establish an Integer accumulator
        // even when its initial value is the untyped literal `0`.
        let mut body_signal_locals = BinderSet::new();
        if integer_index || matches!(&initial_type, SpecValueType::Integer) || expected_integer {
            body_signal_locals.insert(accumulator.clone());
        }
        if integer_index {
            body_signal_locals.insert(item.clone());
        }
        let body_may_be_integer = contains_integer_expression_signal(
            body,
            self.integer_bindings,
            self.click_functions,
            &body_signal_locals,
        );
        let integer_accumulator = integer_index
            || matches!(&initial_type, SpecValueType::Integer)
            || expected_integer
            || body_may_be_integer;

        if !integer_accumulator {
            if uint64_index {
                return Err(ClickError::new(format!(
                    "range fold with uint64 bounds requires an Integer accumulator in {context}; C-valued range folds support only int32 bounds"
                )));
            }
            if initial_type != SpecValueType::Scalar(Some(InterfaceType::Int32)) {
                return Err(ClickError::new(format!(
                    "C-valued range fold requires an int32 accumulator in {context}; other C accumulator types are not supported"
                )));
            }
        }
        let (accumulator_type, item_type) = integer_inference::fold_binders(
            scalar_inference_argument(start_type),
            scalar_inference_argument(end_type),
            integer_accumulator,
        );
        if let Some(actual) = step_type {
            let expected = ClickType::Function {
                parameters: vec![accumulator_type.clone(), item_type.clone()],
                result: Box::new(accumulator_type.clone()),
            };
            if actual != expected {
                return Err(ClickError::new(format!(
                    "range fold step expects {}, got {} in {context}",
                    describe_click_type(&expected),
                    describe_click_type(&actual),
                )));
            }
            let initial_type = self.infer(initial, accumulator_type == ClickType::Integer)?;
            if !spec_value_matches_click_type(&initial_type, &accumulator_type) {
                return Err(ClickError::new(format!(
                    "range fold initial value expects {}, got {} in {context}",
                    describe_click_type(&accumulator_type),
                    describe_spec_value_type(&initial_type),
                )));
            }
        }
        Ok((accumulator_type, item_type))
    }

    fn range_fold_type(
        &self,
        expression: &SyntaxTerm,
        expected_integer: bool,
    ) -> Result<SpecValueType, ClickError> {
        let context = self.context;
        let SyntaxTerm::RangeFold {
            accumulator,
            item,
            body,
            ..
        } = expression
        else {
            unreachable!()
        };
        let (accumulator_type, item_type) =
            self.range_fold_bindings(expression, expected_integer)?;
        let (mut body_variables, mut body_integer_bindings) = self.body_bindings(body);
        for (name, ty) in [(accumulator, &accumulator_type), (item, &item_type)] {
            body_variables.remove(name);
            body_integer_bindings.remove(name);
            match ty {
                ClickType::Integer => {
                    body_integer_bindings.insert(name.clone());
                }
                ClickType::Program(ty) => {
                    body_variables.insert(name.clone(), *ty);
                }
                _ => unreachable!(),
            }
        }
        let body_type = ScopedSpecTypes {
            variables: &body_variables,
            integer_bindings: &body_integer_bindings,
            ..*self
        }
        .infer(body, accumulator_type == ClickType::Integer)?;
        match (accumulator_type, body_type) {
            (ClickType::Integer, SpecValueType::Integer) => Ok(SpecValueType::Integer),
            (ClickType::Integer, _) => Err(ClickError::new(format!(
                "range fold body must preserve Integer accumulator in {context}"
            ))),
            (ClickType::Program(initial), SpecValueType::Scalar(body))
                if body.is_none_or(|body| click_types_compatible(initial, body)) =>
            {
                Ok(SpecValueType::Scalar(Some(initial)))
            }
            _ => Err(ClickError::new(format!(
                "range fold body must preserve accumulator type in {context}"
            ))),
        }
    }
}

fn scoped_scalar_type(value_type: &SpecValueType) -> Option<InterfaceType> {
    match value_type {
        SpecValueType::Scalar(interface_type) => *interface_type,
        _ => None,
    }
}

/// Whether a comparison operand is written with a tuple: a tuple value, a
/// projection or a destructuring. This C-carrier pass reads no datatype
/// schema, so such a comparison is checked by the schema-aware algebraic
/// validation and by lowering instead (`design/tuples.md`).
fn spells_tuple(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::AlgebraicConstructor { variant, .. } => {
            crate::surface::tuples::arity(variant).is_some()
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            arms.iter()
                .any(|arm| crate::surface::tuples::arity(&arm.type_name).is_some())
                || spells_tuple(scrutinee)
        }
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => spells_tuple(inner),
        _ => false,
    }
}

fn validate_ieee_float_equality(
    arguments: &[SyntaxTerm],
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let [left, right] = arguments else {
        return Err(ClickError::new(
            "ieee_eq expects two floating-point operands",
        ));
    };
    let left = infer_contract_expression_type(left, variables, click_functions, context)?;
    let right = infer_contract_expression_type(right, variables, click_functions, context)?;
    if left == right && matches!(left, Some(InterfaceType::Float32 | InterfaceType::Float64)) {
        Ok(())
    } else {
        Err(ClickError::new(format!(
            "ieee_eq expects floating-point operands of the same width in {context}"
        )))
    }
}

fn validate_comparison_expression_types(
    left: &SyntaxTerm,
    operator: ComparisonOperator,
    right: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    if spells_tuple(left) || spells_tuple(right) {
        return Ok(());
    }
    if contains_scoped_expression_shape(left, ScopedExpressionShape::Lambda)
        || contains_scoped_expression_shape(right, ScopedExpressionShape::Lambda)
    {
        let proposition = SyntaxProposition::Comparison {
            left: left.clone(),
            operator,
            right: right.clone(),
        };
        return validate_theorem_proposition_expression_types(
            &proposition,
            variables,
            &BinderSet::new(),
            click_functions,
            context,
        );
    }
    validate_comparison_expression_types_without_lambda(
        left,
        operator,
        right,
        variables,
        click_functions,
        context,
    )
}

fn validate_comparison_expression_types_without_lambda(
    left: &SyntaxTerm,
    operator: ComparisonOperator,
    right: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let mut locals = BinderSet::new();
    let no_integer_parameters = BinderSet::new();
    let left_kind =
        integer_expression_kind(left, &no_integer_parameters, &BinderMap::new(), &mut locals);
    let right_kind = integer_expression_kind(
        right,
        &no_integer_parameters,
        &BinderMap::new(),
        &mut locals,
    );
    if left_kind == Some(true) || right_kind == Some(true) {
        if left_kind.is_none() || right_kind.is_none() {
            return Err(ClickError::new(format!(
                "mathematical Integer expressions cannot be compared with C values in {context}"
            )));
        }
        if operator == ComparisonOperator::In {
            return Err(ClickError::new(format!(
                "mathematical Integer expressions do not support `in` comparisons in {context}"
            )));
        }
        return Ok(());
    }
    let left_type = infer_spec_value_type(left, variables, click_functions, context)?;
    let right_type = infer_spec_value_type(right, variables, click_functions, context)?;
    check_comparison_operands(left, left_type, operator, right, right_type, context)
}

fn check_comparison_operands(
    left: &SyntaxTerm,
    left_type: SpecValueType,
    operator: ComparisonOperator,
    right: &SyntaxTerm,
    right_type: SpecValueType,
    context: &str,
) -> Result<(), ClickError> {
    refuse_bool_literal_comparison(left, &left_type, right, &right_type, context)?;
    refuse_bool_integer_comparison(left, &left_type, operator, right, &right_type, context)?;
    // A generic result may first become known as Integer after
    // substitution. The other operand can be a contextual numeral.
    if left_type == SpecValueType::Integer || right_type == SpecValueType::Integer {
        if (left_type != SpecValueType::Integer && !is_literal_expression(left))
            || (right_type != SpecValueType::Integer && !is_literal_expression(right))
        {
            return Err(ClickError::new(format!(
                "mathematical Integer expressions cannot be compared with C values in {context}"
            )));
        }
        if operator == ComparisonOperator::In {
            return Err(ClickError::new(format!(
                "mathematical Integer expressions do not support `in` comparisons in {context}"
            )));
        }
        return Ok(());
    }
    match (left_type, right_type) {
        (SpecValueType::Function(_) | SpecValueType::Proposition, _)
        | (_, SpecValueType::Function(_) | SpecValueType::Proposition) => Err(ClickError::new(
            "specification functions cannot be compared; apply them to values instead",
        )),

        (SpecValueType::Scalar(element), SpecValueType::Sequence(sequence))
            if operator == ComparisonOperator::In =>
        {
            if let (Some(element), Some(sequence)) = (element, sequence)
                && element != sequence
            {
                return Err(ClickError::new(format!(
                    "membership element type does not match sequence element type in {context}: {} and {}",
                    describe_interface_type(element),
                    describe_interface_type(sequence)
                )));
            }
            Ok(())
        }
        (SpecValueType::Scalar(left_type), SpecValueType::Scalar(right_type)) => {
            // A string slice is no byte slice: `str::as_bytes` gives its
            // bytes as one (`design/rust-slice-values.md`, "String slices").
            let string = |ty: Option<InterfaceType>| ty == Some(InterfaceType::Str.ptr());
            if let (
                Some(InterfaceType::Pointer(
                    interned!(InterfaceType::Slice(_) | InterfaceType::Str),
                )),
                Some(InterfaceType::Pointer(
                    interned!(InterfaceType::Slice(_) | InterfaceType::Str),
                )),
            ) = (left_type, right_type)
                && string(left_type) != string(right_type)
            {
                return Err(ClickError::new(format!(
                    "a string slice is compared with a byte slice in {context}: {} and {}; compare `s.as_bytes()`",
                    describe_interface_type(left_type.unwrap()),
                    describe_interface_type(right_type.unwrap())
                )));
            }
            if let (Some(left_type), Some(right_type)) = (left_type, right_type)
                && left_type.to_kernel_type().is_thin_pointer()
                && right_type.to_kernel_type().is_thin_pointer()
                && !left_type
                    .to_kernel_type()
                    .pointer_types_compatible(right_type.to_kernel_type())
            {
                return Err(ClickError::new(format!(
                    "incompatible pointer comparison in {context}: {} and {}; use a checked byte-view cast to compare byte views",
                    describe_interface_type(left_type),
                    describe_interface_type(right_type)
                )));
            }
            if operator == ComparisonOperator::In {
                Err(ClickError::new(format!(
                    "right operand of `in` must be a sequence in {context}"
                )))
            } else {
                Ok(())
            }
        }
        (SpecValueType::Sequence(left), SpecValueType::Sequence(right)) => {
            if !matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            ) {
                return Err(ClickError::new(format!(
                    "sequences support only `==` and `!=` comparisons in {context}"
                )));
            }
            if let (Some(left), Some(right)) = (left, right)
                && left != right
            {
                return Err(ClickError::new(format!(
                    "sequence element types do not match in {context}: {} and {}",
                    describe_interface_type(left),
                    describe_interface_type(right)
                )));
            }
            Ok(())
        }
        (SpecValueType::Algebraic(left), SpecValueType::Algebraic(right)) => {
            if !matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            ) {
                return Err(ClickError::new(format!(
                    "algebraic values support only `==` and `!=` comparisons in {context}"
                )));
            }
            if left != right {
                return Err(ClickError::new(format!(
                    "algebraic comparison type mismatch in {context}: `{}` and `{}`",
                    describe_click_type(&ClickType::Algebraic(left.clone())),
                    describe_click_type(&ClickType::Algebraic(right.clone()))
                )));
            }
            Ok(())
        }
        // A Rust enum's value read through a reference, `*o`, is a value of
        // that enum's spec type.
        (
            SpecValueType::Scalar(Some(InterfaceType::Parameter(name))),
            SpecValueType::Algebraic(application),
        )
        | (
            SpecValueType::Algebraic(application),
            SpecValueType::Scalar(Some(InterfaceType::Parameter(name))),
        ) if AlgebraicTypeApplication::of_enum_interface_type(InterfaceType::Parameter(name))
            .is_some_and(|value| value.name() == application.name())
            && matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            ) =>
        {
            Ok(())
        }
        _ if operator == ComparisonOperator::In => Err(ClickError::new(format!(
            "`in` requires a scalar element on the left and a sequence on the right in {context}"
        ))),
        _ => Err(ClickError::new(format!(
            "sequence equality requires a sequence on both sides in {context}"
        ))),
    }
}

/// Refuse each comparison of a `bool` literal with a value whose type is
/// known and is not `bool`, anywhere in `proposition`. Contract clauses of a
/// C function are otherwise typed when they are lowered; this one check runs
/// before that so `requires count;` for an integer `count` is a type error,
/// not the claim `count == 1`. A value whose type this pass cannot infer is
/// left to lowering.
pub(super) fn refuse_bool_literal_comparisons(
    proposition: &SyntaxProposition,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let mut pending = vec![(proposition, None::<BinderMap<InterfaceType>>)];
    while let Some((proposition, scoped)) = pending.pop() {
        let scope = scoped.as_ref().unwrap_or(variables);
        match proposition {
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } => {
                let infer = |expression: &SyntaxTerm| {
                    if crate::surface::bool_literal_value(expression).is_some() {
                        return SpecValueType::Scalar(Some(InterfaceType::Bool));
                    }
                    infer_contract_expression_type(expression, scope, click_functions, context)
                        .map(SpecValueType::Scalar)
                        .unwrap_or(SpecValueType::Scalar(None))
                };
                let (left_type, right_type) = (infer(left), infer(right));
                refuse_bool_literal_comparison(left, &left_type, right, &right_type, context)?;
                refuse_bool_integer_comparison(
                    left,
                    &left_type,
                    *operator,
                    right,
                    &right_type,
                    context,
                )?;
            }
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push((right, scoped.clone()));
                pending.push((left, scoped));
            }
            SyntaxProposition::Not(body)
            | SyntaxProposition::At {
                proposition: body, ..
            } => {
                pending.push((body, scoped));
            }
            SyntaxProposition::ForAll {
                click_type,
                name,
                body,
                ..
            }
            | SyntaxProposition::Exists {
                click_type,
                name,
                body,
                ..
            } => {
                let mut body_variables = scope.clone();
                match click_type.interface_type() {
                    Some(interface_type) => body_variables.insert(name.clone(), interface_type),
                    None => body_variables.remove(name),
                };
                pending.push((body, Some(body_variables)));
            }
            SyntaxProposition::RangeAll { item, body, .. }
            | SyntaxProposition::RangeAny { item, body, .. } => {
                let mut body_variables = scope.clone();
                body_variables.remove(item);
                pending.push((body, Some(body_variables)));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Decision D2 (Stage 5, `design/machine-integers.md`): a `Bool` has no
/// integer value and no order. A `Bool` compared with an integer, or two
/// `Bool`s ordered, is refused here when both types are known; lowering
/// refuses the rest.
fn refuse_bool_integer_comparison(
    left: &SyntaxTerm,
    left_type: &SpecValueType,
    operator: ComparisonOperator,
    right: &SyntaxTerm,
    right_type: &SpecValueType,
    context: &str,
) -> Result<(), ClickError> {
    let is_bool = |value_type: &SpecValueType| {
        matches!(value_type, SpecValueType::Scalar(Some(InterfaceType::Bool)))
    };
    let is_integer = |expression: &SyntaxTerm, value_type: &SpecValueType| match value_type {
        SpecValueType::Scalar(Some(InterfaceType::Bool)) => false,
        SpecValueType::Scalar(Some(interface_type)) => interface_type.is_c_integer(),
        SpecValueType::Integer => true,
        SpecValueType::Scalar(None) => is_literal_expression(expression),
        _ => false,
    };
    let describe = crate::surface::diagnostics::describe_contract_expression;
    let ordered = !matches!(
        operator,
        ComparisonOperator::Equal | ComparisonOperator::NotEqual | ComparisonOperator::In
    );
    if ordered && (is_bool(left_type) || is_bool(right_type)) {
        let operand = if is_bool(left_type) { left } else { right };
        return Err(ClickError::new(format!(
            "`{}` is a `Bool`, which has no order, in {context}; compare `Bool` values with `==` or `!=`, or write `{} as int32`",
            describe(operand),
            describe(operand),
        )));
    }
    for (boolean, boolean_type, other, other_type) in [
        (left, left_type, right, right_type),
        (right, right_type, left, left_type),
    ] {
        if is_bool(boolean_type) && is_integer(other, other_type) {
            return Err(ClickError::new(format!(
                "`{}` is a `Bool` and `{}` an integer in {context}; a `Bool` has no integer value: write `{} as int32`, or compare `{}` with `true` or `false`",
                describe(boolean),
                describe(other),
                describe(boolean),
                describe(boolean),
            )));
        }
    }
    Ok(())
}

/// Decision D2 (Stage 5): a `Bool` operand of contract arithmetic, an
/// implicit promotion included, is refused; its integer value is the
/// written cast `b as int32`. Reads the operand types already inferred.
fn refuse_bool_arithmetic_operands(
    operands: [(&SyntaxTerm, Option<InterfaceType>); 2],
    context: &str,
) -> Result<(), ClickError> {
    for (operand, operand_type) in operands {
        if operand_type == Some(InterfaceType::Bool)
            || crate::surface::bool_literal_value(operand).is_some()
        {
            let operand = crate::surface::diagnostics::describe_contract_expression(operand);
            return Err(ClickError::new(format!(
                "`{operand}` is a `Bool` in arithmetic in {context}; a `Bool` has no integer value: write `{operand} as int32`"
            )));
        }
    }
    Ok(())
}

/// `true` and `false` are `bool` values, so they compare only with `bool`
/// values. A value written alone as a proposition is the comparison
/// `value == true`, so this is also what refuses `requires count;` for an
/// integer `count`: Click does not read an integer as a truth value.
fn refuse_bool_literal_comparison(
    left: &SyntaxTerm,
    left_type: &SpecValueType,
    right: &SyntaxTerm,
    right_type: &SpecValueType,
    context: &str,
) -> Result<(), ClickError> {
    for (literal, other, other_type) in [(right, left, left_type), (left, right, right_type)] {
        let Some(literal) = crate::surface::bool_literal_value(literal) else {
            continue;
        };
        let other_type = match other_type {
            SpecValueType::Scalar(Some(InterfaceType::Bool)) => continue,
            SpecValueType::Scalar(Some(interface_type)) => describe_interface_type(*interface_type),
            SpecValueType::Scalar(None) => continue,
            other_type => describe_spec_value_type(other_type),
        };
        return Err(ClickError::new(format!(
            "`{}` has type {other_type}, not Bool, so it is not compared with `{literal}` and is \
             not a proposition on its own in {context}; write a comparison such as `{} != 0`",
            crate::surface::diagnostics::describe_contract_expression(other),
            crate::surface::diagnostics::describe_contract_expression(other),
        )));
    }
    Ok(())
}

pub(super) fn validate_to_nat_argument_type(
    argument: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    // C variables are present in this environment; Integer bindings are
    // resolved by the Integer lowerer. Contextual numerals inherit the
    // conversion's expected Integer type instead of selecting C arithmetic.
    let valid = match argument {
        SyntaxTerm::IntegerLiteral(_) => true,
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => !variables.contains_key(name),
        SyntaxTerm::Negate(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => {
            validate_to_nat_argument_type(inner, variables, click_functions, context)?;
            true
        }
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            validate_to_nat_argument_type(left, variables, click_functions, context)?;
            validate_to_nat_argument_type(right, variables, click_functions, context)?;
            true
        }
        _ => matches!(
            infer_spec_value_type(argument, variables, click_functions, context)?,
            SpecValueType::Integer
        ),
    };
    if valid {
        Ok(())
    } else {
        Err(ClickError::new(format!(
            "to_nat expects an Integer in {context}"
        )))
    }
}

pub(super) fn type_needs_instantiation(click_type: &ClickType) -> bool {
    match click_type {
        ClickType::Proposition => false,
        ClickType::Resource => false,
        ClickType::Parameter(_) => true,
        ClickType::Program(ty) => ty.element_parameter().is_some(),
        ClickType::Function { parameters, result } => {
            parameters.iter().any(type_needs_instantiation) || type_needs_instantiation(result)
        }
        ClickType::Algebraic(application) => {
            application.arguments.iter().any(type_needs_instantiation)
        }
        ClickType::Integer => false,
    }
}

/// A program interface carries an abstract T as a program type. In a
/// logical application, that is the same argument as the lexical T.
/// Normalize on entry to the scalar pass. A C++ resource field List<T>
/// and the result of rest(field) must agree even when only the latter
/// went through generic inference. Concrete enum carriers stay concrete.
fn project_scalar_argument(ty: &mut ClickType) {
    match ty {
        ClickType::Program(InterfaceType::Parameter(name))
            if name.algebraic_type().is_parameter() =>
        {
            *ty = ClickType::Parameter(name.name().to_owned());
        }
        ClickType::Algebraic(app) => app.arguments.iter_mut().for_each(project_scalar_argument),
        _ => {}
    }
}

fn scalar_application(mut app: AlgebraicTypeApplication) -> SpecValueType {
    app.arguments.iter_mut().for_each(project_scalar_argument);
    SpecValueType::Algebraic(app)
}

fn scalar_inference_argument(value: SpecValueType) -> Option<ClickType> {
    match value {
        SpecValueType::Algebraic(app) => Some(ClickType::Algebraic(app)),
        SpecValueType::Scalar(Some(ty)) => {
            let mut argument = AlgebraicTypeApplication::of_enum_interface_type(ty)
                .map_or(ClickType::Program(ty), ClickType::Algebraic);
            project_scalar_argument(&mut argument);
            Some(argument)
        }
        SpecValueType::Integer => Some(ClickType::Integer),
        SpecValueType::Scalar(None)
        | SpecValueType::Sequence(_)
        | SpecValueType::Function(_)
        | SpecValueType::Proposition => None,
    }
}

// Inference projects a scalar carrier back to the caller's lexical T.
// Restore that carrier only for a resolved result. If the scalar pass
// lacked evidence, the callee's own parameter is still unknown here.
fn instantiated_result_type(ty: &ClickType) -> Result<SpecValueType, ClickError> {
    if let ClickType::Parameter(name) = ty {
        return Ok(SpecValueType::Scalar(Some(InterfaceType::Parameter(
            crate::kernel::TypeParameterName::intern(name),
        ))));
    }
    function_result_type(ty)
}

fn function_result_type(ty: &ClickType) -> Result<SpecValueType, ClickError> {
    Ok(match ty {
        ClickType::Proposition => SpecValueType::Proposition,
        ClickType::Resource => {
            return Err(ClickError::new(
                "Resource function results are not supported",
            ));
        }
        ClickType::Integer => SpecValueType::Integer,
        ClickType::Program(interface_type) => SpecValueType::Scalar(Some(*interface_type)),
        ClickType::Algebraic(application) => scalar_application(application.clone()),
        ClickType::Function { .. } | ClickType::Parameter(_) => SpecValueType::Scalar(None),
    })
}

fn checked_let_body(
    name: &SurfaceBinder,
    click_type: Option<&ClickType>,
    value: &SyntaxTerm,
    body: &SyntaxTerm,
    mut value_type: SpecValueType,
    context: &str,
    infer: &mut dyn FnMut(&SyntaxTerm) -> Result<SpecValueType, ClickError>,
) -> Result<SyntaxTerm, ClickError> {
    if let Some(expected) = click_type
        && !spec_value_matches_click_type(&value_type, expected)
        && let Some(narrow) =
            narrow_arithmetic_value_type(value, expected, &format!("`let {name}`"), infer)?
    {
        value_type = narrow;
    }
    if let Some(expected) = click_type
        && !spec_value_matches_click_type(&value_type, expected)
    {
        return Err(ClickError::new(format!(
            "let binding `{name}` expects {}, got {} in {context}",
            describe_click_type(expected),
            describe_spec_value_type(&value_type)
        )));
    }
    substitute_contract_expression(body, &BTreeMap::from([(name.clone(), value.clone())]))
        .map_err(ClickError::new)
}

fn infer_spec_value_type(
    expression: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<SpecValueType, ClickError> {
    if let SyntaxTerm::Binding(name) = expression
        && !variables.contains_key(name)
        && let Some(ty) = callback_binding_type(name, click_functions)
    {
        return Ok(SpecValueType::Function(ty));
    }
    match expression {
        SyntaxTerm::MachineContext(..) => infer_scoped_spec_value_type(
            expression,
            variables,
            &BinderSet::new(),
            click_functions,
            context,
            false,
        ),
        SyntaxTerm::IntegerContext(value) => infer_scoped_spec_value_type(
            value,
            variables,
            &BinderSet::new(),
            click_functions,
            context,
            true,
        ),

        SyntaxTerm::Proposition(_) => Ok(SpecValueType::Proposition),
        SyntaxTerm::Lambda {
            parameters, result, ..
        } => Ok(SpecValueType::Function(lambdas::signature(
            parameters, result,
        ))),
        SyntaxTerm::Apply { function, .. } => Ok(
            match if let SyntaxTerm::Binding(name) = function.as_ref()
                && let Some(callback) = callback_binding(name, click_functions)
            {
                callback.return_type.clone()
            } else {
                lambdas::application_result_type(function).map_err(ClickError::new)?
            } {
                ClickType::Proposition => SpecValueType::Proposition,
                ClickType::Integer => SpecValueType::Integer,
                ClickType::Program(ty) => SpecValueType::Scalar(Some(ty)),
                ClickType::Algebraic(ty) => scalar_application(ty),
                ty @ ClickType::Function { .. } => SpecValueType::Function(ty),
                ClickType::Parameter(_) | ClickType::Resource => SpecValueType::Scalar(None),
            },
        ),

        SyntaxTerm::ResourceField(access) if access.click_type == Some(ClickType::Integer) => {
            Ok(SpecValueType::Integer)
        }
        SyntaxTerm::ResourceField(access)
            if matches!(access.click_type, Some(ClickType::Algebraic(_))) =>
        {
            let Some(ClickType::Algebraic(application)) = &access.click_type else {
                unreachable!()
            };
            Ok(scalar_application(application.clone()))
        }
        SyntaxTerm::Package { form, .. } => Ok(scalar_application(form.result())),
        SyntaxTerm::TypeOf(_) | SyntaxTerm::TypeValue(_) => Ok(SpecValueType::Algebraic(
            AlgebraicTypeApplication::concrete("type"),
        )),
        SyntaxTerm::AlgebraicVariable { algebraic_type, .. }
        | SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
            Ok(scalar_application(algebraic_type.clone()))
        }
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => {
            let then_type =
                infer_spec_value_type(then_branch, variables, click_functions, context)?;
            let else_type =
                infer_spec_value_type(else_branch, variables, click_functions, context)?;
            match (then_type, else_type) {
                (SpecValueType::Algebraic(a), SpecValueType::Algebraic(b)) if a == b => {
                    Ok(SpecValueType::Algebraic(a))
                }
                (SpecValueType::Algebraic(_), _) | (_, SpecValueType::Algebraic(_)) => {
                    Err(ClickError::new(format!(
                        "conditional branches must have the same algebraic type in {context}"
                    )))
                }
                (SpecValueType::Scalar(a), SpecValueType::Scalar(b)) => {
                    Ok(SpecValueType::Scalar(match (a, b) {
                        (Some(a), Some(b)) => conditional_scalar_type(a, b),
                        (Some(ty), None) | (None, Some(ty)) => Some(ty),
                        (None, None) => None,
                    }))
                }
                (then_type, else_type) if then_type == else_type => Ok(then_type),
                (then_type, else_type) => Err(ClickError::new(format!(
                    "conditional branches have types {} and {} in {context}",
                    describe_spec_value_type(&then_type),
                    describe_spec_value_type(&else_type),
                ))),
            }
        }
        SyntaxTerm::AlgebraicMatch { arms, .. } => {
            // A machine context marks every result. The algebraic validator
            // checks those bodies under their instantiated fields. Rechecking
            // them here would read shadowed names from outside the match.
            if let Some(first) = arms.first()
                && let SyntaxTerm::MachineContext(ty, _) = &first.body
                && arms
                    .iter()
                    .all(|arm| matches!(&arm.body, SyntaxTerm::MachineContext(t, _) if t == ty))
            {
                return Ok(SpecValueType::Scalar(Some(*ty)));
            }
            if let Some(first) = arms.first()
                && let SpecValueType::Algebraic(application) =
                    infer_spec_value_type(&first.body, variables, click_functions, context)?
            {
                return Ok(SpecValueType::Algebraic(application));
            }
            Ok(SpecValueType::Scalar(infer_contract_expression_type(
                expression,
                variables,
                click_functions,
                context,
            )?))
        }
        SyntaxTerm::SequenceLiteral(elements) => {
            let mut element_type = None;
            for element in elements {
                let actual =
                    infer_contract_expression_type(element, variables, click_functions, context)?;
                if let Some(actual) = actual
                    && !sequence_element_type_supported(actual)
                {
                    return Err(ClickError::new(format!(
                        "{} is not a supported sequence element type in {context}",
                        describe_interface_type(actual)
                    )));
                }
                if let (Some(expected), Some(actual)) = (element_type, actual)
                    && actual != expected
                {
                    return Err(ClickError::new(format!(
                        "sequence literal mixes {} and {} elements in {context}",
                        describe_interface_type(expected),
                        describe_interface_type(actual)
                    )));
                }
                element_type = element_type.or(actual);
            }
            Ok(SpecValueType::Sequence(element_type))
        }
        SyntaxTerm::SequenceConcat(left, right) => {
            let SpecValueType::Sequence(left) =
                infer_spec_value_type(left, variables, click_functions, context)?
            else {
                return Err(ClickError::new(format!(
                    "left operand of `++` is not a sequence in {context}"
                )));
            };
            let SpecValueType::Sequence(right) =
                infer_spec_value_type(right, variables, click_functions, context)?
            else {
                return Err(ClickError::new(format!(
                    "right operand of `++` is not a sequence in {context}"
                )));
            };
            if let (Some(left), Some(right)) = (left, right)
                && left != right
            {
                return Err(ClickError::new(format!(
                    "`++` element types do not match in {context}: {} and {}",
                    describe_interface_type(left),
                    describe_interface_type(right)
                )));
            }
            Ok(SpecValueType::Sequence(left.or(right)))
        }
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => infer_spec_value_type(inner, variables, click_functions, context),
        expression @ SyntaxTerm::RangeFold { .. } => infer_scoped_spec_value_type(
            expression,
            variables,
            &BinderSet::new(),
            click_functions,
            context,
            false,
        ),
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            // Unsuffixed numeric syntax is deliberately kept untyped until
            // its surrounding spec expression supplies a context.  A typed
            // Integer let is one such context, including a theorem with no
            // Integer parameter at all.
            let value_type =
                if matches!(click_type, Some(ClickType::Integer)) && is_literal_expression(value) {
                    SpecValueType::Integer
                } else {
                    infer_spec_value_type(value, variables, click_functions, context)?
                };
            let substituted = checked_let_body(
                name,
                click_type.as_ref(),
                value,
                body,
                value_type,
                context,
                &mut |leaf| infer_spec_value_type(leaf, variables, click_functions, context),
            )?;
            infer_spec_value_type(&substituted, variables, click_functions, context)
        }
        expression @ SyntaxTerm::Call { name, .. } if is_integer_truncation(name) => {
            infer_scoped_spec_value_type(
                expression,
                variables,
                &BinderSet::new(),
                click_functions,
                context,
                true,
            )
        }
        SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
            let argument = integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
            if let SpecValueType::Algebraic(application) =
                infer_spec_value_type(argument, variables, click_functions, context)?
            {
                if can_observe_algebraic_integer(&application) {
                    return Ok(SpecValueType::Integer);
                }
                return Err(ClickError::new(
                    "to_integer expects a machine integer or Nat",
                ));
            }
            if let Some(actual) =
                infer_contract_expression_type(argument, variables, click_functions, context)?
                && !can_check_integer_at_instantiation(actual)
            {
                return Err(ClickError::new(
                    "to_integer expects a signed or unsigned machine integer",
                ));
            }
            Ok(SpecValueType::Integer)
        }
        SyntaxTerm::Call { name, arguments } if name == "to_nat" => {
            let argument = integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
            validate_to_nat_argument_type(argument, variables, click_functions, context)?;
            Ok(SpecValueType::Algebraic(
                AlgebraicTypeApplication::concrete("Nat"),
            ))
        }
        SyntaxTerm::Call { name, arguments } => {
            let Some(function) = click_functions.get(name) else {
                return Ok(SpecValueType::Scalar(infer_contract_expression_type(
                    expression,
                    variables,
                    click_functions,
                    context,
                )?));
            };
            // This pass determines the result's value category from C carrier
            // types. Generic argument consistency is checked with the full
            // logical types; do not repeat it after erasing struct tags when
            // the result does not depend on the substitution.
            let substitution = if function.type_parameters.is_empty()
                || !type_needs_instantiation(&function.return_type)
            {
                None
            } else {
                let actual_types = arguments
                    .iter()
                    .zip(&function.parameters)
                    .map(|(argument, parameter)| {
                        integer_inference::infer(
                            argument,
                            integer_inference::Context::Argument(parameter.click_type()),
                            &|term| {
                                infer_spec_value_type(term, variables, click_functions, context)
                                    .map(scalar_inference_argument)
                            },
                        )
                    })
                    .collect::<Result<Vec<_>, ClickError>>()?;
                Some(
                    generics::infer_type_substitution(
                        "function",
                        name,
                        &function.type_parameters,
                        function
                            .parameters
                            .iter()
                            .map(|parameter| parameter.click_type()),
                        arguments,
                        actual_types,
                    )
                    .map_err(ClickError::new)?,
                )
            };
            let return_type = substitution
                .as_ref()
                .map(|substitution| {
                    generics::instantiate_click_type(&function.return_type, substitution)
                        .map_err(ClickError::new)
                })
                .transpose()?;
            match return_type {
                Some(ty) => instantiated_result_type(&ty),
                None => function_result_type(&function.return_type),
            }
        }
        _ => Ok(SpecValueType::Scalar(infer_contract_expression_type(
            expression,
            variables,
            click_functions,
            context,
        )?)),
    }
}

fn sequence_element_type_supported(interface_type: InterfaceType) -> bool {
    crate::kernel::SequenceType::of(interface_type.to_kernel_type()).is_some()
}

fn validate_resource_subject_expression_types(
    resource: &ResourceSubject,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let check_arguments =
        |name: &str, arguments: &[SyntaxTerm], parameter_types: &[InterfaceType]| {
            for (index, argument) in arguments.iter().enumerate() {
                if matches!(resource, ResourceSubject::Authority(_))
                    && matches!(argument, SyntaxTerm::ResourceWildcard)
                {
                    continue;
                }
                let actual =
                    infer_contract_expression_type(argument, variables, click_functions, context)?;
                if let (Some(actual), Some(&expected)) = (actual, parameter_types.get(index)) {
                    check_resource_argument_type(name, index, argument, expected, actual, context)?;
                }
            }
            Ok(())
        };
    match resource {
        ResourceSubject::At { resource, .. } => validate_resource_subject_expression_types(
            resource,
            variables,
            click_functions,
            context,
        ),
        ResourceSubject::Emp => Ok(()),
        ResourceSubject::Star(left, right) => {
            validate_resource_subject_expression_types(left, variables, click_functions, context)?;
            validate_resource_subject_expression_types(right, variables, click_functions, context)
        }
        ResourceSubject::Footprint(_)
        | ResourceSubject::ParameterObject { .. }
        | ResourceSubject::RegionResource { .. }
        | ResourceSubject::Parameter { .. }
        | ResourceSubject::Shadowed { .. }
        | ResourceSubject::Instance { .. }
        | ResourceSubject::Captured { .. } => Ok(()),
        ResourceSubject::Memory(segment) => {
            validate_contract_segment_expression_types(segment, variables, click_functions, context)
        }
        ResourceSubject::SavedMemory { base, start, end } => {
            for expression in [base, start].into_iter().chain(end.iter()) {
                infer_contract_expression_type(expression, variables, click_functions, context)?;
            }
            Ok(())
        }
        ResourceSubject::Declared {
            name,
            arguments,
            parameter_types,
            ..
        } => check_arguments(name, arguments, parameter_types),
        ResourceSubject::Authority(protected) => match protected.as_ref() {
            ResourceClause::Declared {
                name,
                arguments,
                parameter_types,
                ..
            } => check_arguments(name, arguments, parameter_types),
            _ => Ok(()),
        },
    }
}

pub(super) fn validate_pure_theorem_proof(
    theorem_name: &str,
    proof: &SourceProof,
) -> Result<(), ClickError> {
    match proof {
        SourceProof::Default => Ok(()),
        SourceProof::Tactic(SmartTactic::ImplicitTail | SmartTactic::Solve) => Ok(()),
        SourceProof::Script(tactics) => validate_pure_theorem_tactics(theorem_name, tactics),
    }
}

fn validate_pure_theorem_tactics(
    theorem_name: &str,
    tactics: &[ProofTactic],
) -> Result<(), ClickError> {
    for tactic in tactics {
        match tactic {
            ProofTactic::Readings(readings) => validate_pure_theorem_tactics(
                theorem_name,
                std::slice::from_ref(readings.written()),
            )?,
            ProofTactic::Synthetic(inner) => {
                validate_pure_theorem_tactics(theorem_name, std::slice::from_ref(inner))?;
            }
            ProofTactic::Reveal(_)
            | ProofTactic::Induct { .. }
            | ProofTactic::ApplyInduction { .. }
            | ProofTactic::ApplyFact(_)
            | ProofTactic::ApplyFactUsing { .. }
            | ProofTactic::ApplyTheorem(_)
            | ProofTactic::PlannedStep(_)
            | ProofTactic::CheckTerminationLocal(_)
            | ProofTactic::CheckTerminationComponent { .. }
            | ProofTactic::CheckTerminationCallbacks
            | ProofTactic::CloseByFact
            | ProofTactic::Close
            | ProofTactic::CloseUnreachable
            | ProofTactic::CheckUintn(_)
            | ProofTactic::ArithmeticUsing(_)
            | ProofTactic::Intro
            | ProofTactic::IntroAs(_)
            | ProofTactic::IntroBinder(_)
            | ProofTactic::Enumerate
            | ProofTactic::Rewrite(_)
            | ProofTactic::Instantiate { .. }
            | ProofTactic::Witness(_)
            | ProofTactic::LetSatisfy(_)
            | ProofTactic::Solve
            | ProofTactic::ImplicitSolve
            | ProofTactic::Finish
            | ProofTactic::Deduce(_) => {}
            ProofTactic::IntroBlock { body, .. } => {
                validate_pure_theorem_tactics(theorem_name, body)?;
            }
            ProofTactic::Match(proof_match) => {
                for arm in &proof_match.arms {
                    validate_pure_theorem_tactics(theorem_name, &arm.tactics)?;
                }
            }
            ProofTactic::If(proof_if) => {
                validate_pure_theorem_tactics(theorem_name, &proof_if.then_tactics)?;
                validate_pure_theorem_tactics(theorem_name, &proof_if.else_tactics)?;
            }
            ProofTactic::All(all) => {
                for arm in &all.arms {
                    validate_pure_theorem_tactics(theorem_name, &arm.tactics)?;
                }
            }
            ProofTactic::Both(both) => {
                validate_pure_theorem_tactics(theorem_name, &both.left_tactics)?;
                validate_pure_theorem_tactics(theorem_name, &both.right_tactics)?;
            }
            ProofTactic::Cases(proof_cases) => {
                for arm in proof_cases.arms() {
                    validate_pure_theorem_tactics(theorem_name, arm.tactics())?;
                }
            }
            ProofTactic::Have(proof_have) => {
                validate_pure_theorem_proof(theorem_name, &proof_have.proof)?;
            }
            ProofTactic::Branch(_)
            | ProofTactic::SwitchBranch(_)
            | ProofTactic::CallOutcomes(_)
            | ProofTactic::Loop(_)
            | ProofTactic::Open(_)
            | ProofTactic::PointLet { .. } => {
                return Err(ClickError::new(format!(
                    "execution tactic `{}` is not available in the pure proof for theorem `{theorem_name}`",
                    tactic_name(tactic)
                )));
            }
            ProofTactic::CloseInvariantsBy(_)
            | ProofTactic::CloseInvariants
            | ProofTactic::Step
            | ProofTactic::StepContract(_)
            | ProofTactic::StepBind(_)
            | ProofTactic::StepCall(_)
            | ProofTactic::StepProved { .. }
            | ProofTactic::UserTactic(_)
            | ProofTactic::SmartExecute
            | ProofTactic::ExecuteUntil(_)
            | ProofTactic::ObserveResource(_)
            | ProofTactic::ObserveSubject(_)
            | ProofTactic::Iterated(_)
            | ProofTactic::UnfoldResource(_)
            | ProofTactic::DestroyResource(_)
            | ProofTactic::UnfoldWitnesses { .. }
            | ProofTactic::FoldResource(_)
            | ProofTactic::CreateResource(_)
            | ProofTactic::ReleaseView(_)
            | ProofTactic::Sorry => {
                return Err(ClickError::new(format!(
                    "tactic `{}` is not available in the pure proof for theorem `{theorem_name}`",
                    tactic_name(tactic)
                )));
            }
        }
    }
    Ok(())
}

pub(in crate::surface) fn tactic_name(tactic: &ProofTactic) -> &'static str {
    match tactic {
        ProofTactic::ApplyFact(_) | ProofTactic::ApplyFactUsing { .. } => "apply",
        ProofTactic::Synthetic(inner) => tactic_name(inner),
        ProofTactic::Readings(readings) => tactic_name(readings.written()),
        ProofTactic::PointLet { .. } => "let",
        ProofTactic::Step
        | ProofTactic::StepBind(_)
        | ProofTactic::StepContract(_)
        | ProofTactic::StepCall(_)
        | ProofTactic::StepProved { .. } => "step",
        ProofTactic::UserTactic(_) => "tactic",
        ProofTactic::SmartExecute => "implicit tail",
        ProofTactic::ExecuteUntil(_) => "step_until",
        ProofTactic::Reveal(_) => "reveal",
        ProofTactic::UnfoldResource(_) | ProofTactic::UnfoldWitnesses { .. } => "unfold",
        ProofTactic::FoldResource(_) => "fold",
        ProofTactic::CreateResource(_) => "create",
        ProofTactic::DestroyResource(_) => "destroy",
        ProofTactic::ReleaseView(_) => "release_view",
        ProofTactic::Induct { .. } => "induct",
        ProofTactic::Match(_) => "match",
        ProofTactic::ApplyInduction { .. } => "apply",
        ProofTactic::ApplyTheorem(_) | ProofTactic::PlannedStep(_) => "apply",
        ProofTactic::Have(_) => "have",
        ProofTactic::Open(_) => "with",
        ProofTactic::If(_) => "if",
        ProofTactic::Cases(_) => "cases",
        ProofTactic::Both(_) | ProofTactic::All(_) => "all",
        ProofTactic::Branch(_) | ProofTactic::SwitchBranch(_) => "branch",
        ProofTactic::Finish => "finish",
        ProofTactic::CallOutcomes(_) => "outcomes",
        ProofTactic::Loop(_) => "loop",
        ProofTactic::ObserveResource(_) | ProofTactic::ObserveSubject(_) => "observe",
        ProofTactic::Iterated(tactic) => tactic.name(),
        ProofTactic::Witness(_) => "witness",
        ProofTactic::LetSatisfy(_) => "obtain",
        ProofTactic::Sorry => "sorry",
        ProofTactic::CheckTerminationLocal(_) => "check_termination_local",
        ProofTactic::CheckTerminationComponent { .. } => "check_termination_component",
        ProofTactic::CheckTerminationCallbacks => "check_termination_callbacks",
        ProofTactic::Close | ProofTactic::CloseUnreachable => "close",
        ProofTactic::CloseByFact => "close",
        ProofTactic::CheckUintn(_) => "check_uintn",
        ProofTactic::ArithmeticUsing(_) => "arithmetic",
        ProofTactic::Intro
        | ProofTactic::IntroAs(_)
        | ProofTactic::IntroBinder(_)
        | ProofTactic::IntroBlock { .. } => "intro",
        ProofTactic::Enumerate => "enumerate",
        ProofTactic::CloseInvariants => "close_invariants",
        ProofTactic::CloseInvariantsBy(_) => "close_invariants",
        ProofTactic::Rewrite(_) => "rewrite",
        ProofTactic::Instantiate { .. } => "instantiate",
        ProofTactic::Solve => "solve",
        ProofTactic::ImplicitSolve => "implicit tail",
        ProofTactic::Deduce(_) => "deduce",
    }
}

pub(super) fn reject_duplicate_owned_declared_resource_clauses<'a>(
    _resources: impl IntoIterator<Item = &'a ResourceClause>,
    _context: &str,
) -> Result<(), ClickError> {
    // Declared resources are quantitative. Repeated owned clauses require or
    // provide repeated units; they are not malformed declarations. Raw memory
    // retains its separate overlap validity rules in the kernel algebra.
    Ok(())
}

pub(in crate::surface) fn describe_resource_clause(resource: &ResourceClause) -> String {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => format!(
            "if {} {{ {}; }}",
            crate::surface::diagnostics::describe_click_proposition(condition),
            describe_resource_clause(resource)
        ),
        ResourceClause::Named { binding, .. } if binding.from_call => binding.name.clone(),
        ResourceClause::Named { binding, resource } => {
            format!("{}: {}", binding.name, describe_resource_clause(resource))
        }
        ResourceClause::Quantified { quantity, resource } => format!(
            "{} of {}",
            describe_contract_expression(quantity),
            describe_resource_clause(resource)
        ),
        ResourceClause::ViewMemory(segment) => format!(
            "views {}",
            crate::surface::diagnostics::describe_contract_segment(segment)
        ),
        ResourceClause::OwnMemory(segment) => format!(
            "owns {}",
            crate::surface::diagnostics::describe_contract_segment(segment)
        ),
        ResourceClause::MemoryAggregate { access, segments } => {
            let verb = match access {
                ResourceAccessMode::Own => "owns",
                ResourceAccessMode::View => "views",
            };
            format!(
                "{verb} aggregate {{{}}}",
                segments
                    .iter()
                    .map(describe_contract_segment)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        ResourceClause::Declared {
            access,
            name,
            arguments,
            type_schema: _,
            resource_type_arguments,
            resource_arguments,
            ..
        } => {
            let resource = format!(
                "{name}({})",
                arguments
                    .iter()
                    .map(describe_contract_expression)
                    .chain(
                        resource_arguments
                            .iter()
                            .map(|reference| reference.name.clone())
                    )
                    .chain(resource_type_arguments.iter().map(describe_resource_clause))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            match access {
                ResourceAccessMode::Own => resource,
                ResourceAccessMode::View => format!("view {resource}"),
            }
        }
        ResourceClause::Iterated(clause) => {
            crate::surface::lowering::describe_iterated_clause(clause)
        }
    }
}

pub(in crate::surface) use crate::program_types::{
    describe_callback_signature, describe_interface_type,
};
pub(in crate::surface) fn describe_click_type(click_type: &ClickType) -> String {
    match click_type {
        ClickType::Proposition => "Prop".into(),
        ClickType::Resource => "Resource".into(),
        ClickType::Function { parameters, result } => format!(
            "fn({}) -> {}",
            parameters
                .iter()
                .map(describe_click_type)
                .collect::<Vec<_>>()
                .join(", "),
            describe_click_type(result)
        ),
        ClickType::Parameter(name) => name.clone(),
        ClickType::Program(interface_type) => describe_interface_type(*interface_type),
        ClickType::Integer => "Integer".to_string(),
        ClickType::Algebraic(application)
            if crate::surface::tuples::arity(&application.name).is_some() =>
        {
            crate::surface::tuples::spell(
                &application
                    .arguments
                    .iter()
                    .map(describe_click_type)
                    .collect::<Vec<_>>(),
            )
        }
        ClickType::Algebraic(application) => {
            if application.arguments.is_empty() {
                application.name.clone()
            } else {
                format!(
                    "{}<{}>",
                    application.name,
                    application
                        .arguments
                        .iter()
                        .map(describe_click_type)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
    }
}

/// Whether an array of `actual` elements may be passed where a predicate or
/// theorem reads `expected` elements: the same type, or two character types,
/// whose one-byte cells the kernel reads through either signedness as the
/// same eight bits.
pub(crate) fn array_ref_elements_compatible(
    actual: crate::kernel::ProgramType,
    expected: crate::kernel::ProgramType,
) -> bool {
    use crate::kernel::ProgramType;
    actual == expected
        || matches!(
            (actual, expected),
            (ProgramType::Int8, ProgramType::UInt8) | (ProgramType::UInt8, ProgramType::Int8)
        )
}

/// [`click_types_compatible`] for an argument of a predicate or pure
/// function, which also passes a signed character pointer as `uint8` bytes, so a
/// specification such as `string::readable(s)` reads a C string's bytes. Under
/// either signedness of `char` this reads the same objects: the kernel
/// lets a character type read a one-byte cell of the other signedness as the
/// same eight bits (C11 6.5p7), so `bytes[k] == '\0'` holds exactly when the
/// string's `char` is zero. C signatures keep the types distinct.
pub(in crate::surface) fn click_argument_types_compatible(
    actual: InterfaceType,
    expected: InterfaceType,
) -> bool {
    matches!(
        (actual, expected),
        (
            InterfaceType::Pointer(interned!(InterfaceType::Char(_)))
                | InterfaceType::Array(interned!(InterfaceType::Char(_)), _)
                | InterfaceType::Pointer(interned!(InterfaceType::Int8))
                | InterfaceType::Array(interned!(InterfaceType::Int8), _),
            InterfaceType::Pointer(interned!(InterfaceType::UInt8))
                | InterfaceType::Array(interned!(InterfaceType::UInt8), _),
        )
    ) || click_types_compatible(actual, expected)
}

/// Whether a value of arithmetic type `actual` converts implicitly to
/// `expected` in Click syntax: exactly when every value of `actual` is a
/// value of `expected`, so the conversion never changes a value. Narrowing,
/// a change of sign and a float's integer part must be written. C source
/// keeps C's own conversions; this is the rule for Click's typed positions.
pub(in crate::surface) fn implicitly_converts(
    actual: InterfaceType,
    expected: InterfaceType,
) -> bool {
    use crate::kernel::ProgramType;
    let (actual, expected) = (actual.to_kernel_type(), expected.to_kernel_type());
    if actual == expected {
        return true;
    }
    let integer = |ty: ProgramType| crate::kernel::MachineIntegerType::from_program_type(ty);
    // A float holds an integer exactly when its significand covers the
    // integer's magnitude bits: 24 for `float`, 53 for `double`.
    let significand = |ty: ProgramType| match ty {
        ProgramType::Float32 => Some(24),
        ProgramType::Float64 => Some(53),
        _ => None,
    };
    match (integer(actual), integer(expected)) {
        (Some(from), Some(to)) => to.contains(from),
        (Some(from), None) => significand(expected)
            .is_some_and(|digits| from.bits() - u32::from(from.is_signed()) <= digits),
        (None, None) => actual == ProgramType::Float32 && expected == ProgramType::Float64,
        (None, Some(_)) => false,
    }
}

/// Whether `argument`, when it is an integer literal (negated or not), is a
/// value of the integer type `expected`; `None` for any other argument or
/// type. A literal takes its position's type when it holds its value, and
/// is refused rather than wrapped when it does not.
pub(in crate::surface) fn literal_fits(
    argument: &SyntaxTerm,
    expected: InterfaceType,
) -> Option<bool> {
    literal_value(argument, expected).map(|value| value.is_some())
}

/// The value of an integer literal that the integer type `expected` holds.
pub(in crate::surface) fn literal_at(
    argument: &SyntaxTerm,
    expected: InterfaceType,
) -> Option<crate::kernel::MachineIntegerConstant> {
    literal_value(argument, expected).flatten()
}

fn literal_value(
    argument: &SyntaxTerm,
    expected: InterfaceType,
) -> Option<Option<crate::kernel::MachineIntegerConstant>> {
    let text = match argument {
        SyntaxTerm::IntegerLiteral(text) => text.clone(),
        SyntaxTerm::Negate(inner) => match inner.as_ref() {
            SyntaxTerm::IntegerLiteral(text) => format!("-{text}"),
            _ => return None,
        },
        _ => return None,
    };
    let ty = crate::kernel::MachineIntegerType::from_program_type(expected.to_kernel_type())?;
    Some(crate::kernel::MachineIntegerConstant::parse_decimal(
        ty, &text,
    ))
}

pub(in crate::surface) fn click_types_compatible(
    actual: InterfaceType,
    expected: InterfaceType,
) -> bool {
    match (actual, expected) {
        (InterfaceType::Array(element, _), InterfaceType::Pointer(pointee))
        | (InterfaceType::Pointer(pointee), InterfaceType::Array(element, _)) => {
            element.get().erase_long_rank() == pointee.get().erase_long_rank()
        }
        (actual, InterfaceType::Bool) if actual.is_thin_pointer() => true,
        (
            InterfaceType::Int8
            | InterfaceType::Int16
            | InterfaceType::Int32
            | InterfaceType::UInt8
            | InterfaceType::UInt16,
            InterfaceType::UInt32,
        ) => true,
        // `void *` and Click's untyped `Pointer` state no pointee, so each
        // converts to and from every object pointer type.
        (actual, expected)
            if actual.is_object_pointer()
                && expected.is_object_pointer()
                && [actual, expected].iter().any(|ty| {
                    matches!(
                        ty,
                        InterfaceType::Pointer(interned!(InterfaceType::Void))
                            | InterfaceType::Pointer(interned!(InterfaceType::Opaque))
                    )
                }) =>
        {
            true
        }
        (actual, expected) if actual.is_c_arithmetic() && expected.is_c_arithmetic() => {
            implicitly_converts(actual, expected)
        }
        // A generic slice, `Slice<T>`, takes a slice of any element, but not
        // a string slice, and a generic `T*` a pointer to any element; the
        // call's type arguments are inferred, and checked, by unification.
        (
            InterfaceType::Pointer(interned!(InterfaceType::Slice(_))),
            InterfaceType::Pointer(
                interned!(InterfaceType::Slice(interned!(InterfaceType::Parameter(_)))),
            ),
        ) => true,
        (actual, InterfaceType::Pointer(interned!(InterfaceType::Parameter(_))))
            if actual.subscript_type().is_some() =>
        {
            true
        }
        _ => actual == expected,
    }
}

/// Whether `actual` may be passed for parameter `index` of resource `name`.
/// A resource argument follows the predicate rule,
/// [`click_argument_types_compatible`]: a character pointer is passed as
/// `uint8` bytes, so `cstr_at(s, n)` takes a C `char *s`. An integer converts
/// only where the parameter's type holds its every value
/// ([`implicitly_converts`]), and a literal where it holds the literal.
fn check_resource_argument_type(
    name: &str,
    index: usize,
    argument: &SyntaxTerm,
    expected: InterfaceType,
    actual: InterfaceType,
    context: &str,
) -> Result<(), ClickError> {
    // `allocation`'s size also takes a literal only its `uint64` form holds.
    if literal_fits(argument, expected) == Some(false)
        && name != ResourceFact::ALLOCATION_RESOURCE_NAME
    {
        return Err(ClickError::new(format!(
            "resource `{name}` argument {index}: `{}` is not a value of {} in {context}",
            crate::surface::diagnostics::describe_contract_expression(argument),
            describe_interface_type(expected)
        )));
    }
    if resource_types_compatible(name, index, actual, expected)
        || crate::surface::lowering::argument_is_null_pointer_constant(argument, expected)
        || literal_fits(argument, expected) == Some(true)
    {
        return Ok(());
    }
    let message = if name == ResourceFact::ALLOCATION_RESOURCE_NAME && index == 1 {
        format!(
            "resource `{name}` argument {index} expects int32 or uint64, got {} in {context}: \
             the byte count is a heap block's size, a 32-bit `int32` or a 64-bit `uint64` \
             (`size_t`) one; a signed 64-bit size is stated through its `size_t` conversion, \
             such as `allocation(result, bytes as uint64)`",
            describe_interface_type(actual)
        )
    } else {
        format!(
            "resource `{name}` argument {index} expects {}, got {} in {context}{}",
            describe_interface_type(expected),
            describe_interface_type(actual),
            super::algebraic_types::written_conversion_hint(actual, expected)
        )
    };
    Err(ClickError::new(message))
}

/// Argument 1 of `allocation` is the heap block's size: declared `int32`,
/// it also takes a 64-bit `uint64` (`size_t`) byte count, the size of a
/// block whose size is a symbolic `size_t` (`design/heap-allocation-sizes.md`, D4).
fn resource_types_compatible(
    name: &str,
    index: usize,
    actual: InterfaceType,
    expected: InterfaceType,
) -> bool {
    if name == ResourceFact::ALLOCATION_RESOURCE_NAME
        && index == 1
        && matches!(actual, InterfaceType::UInt64(_))
    {
        return true;
    }
    if name == ResourceFact::ALLOCATION_RESOURCE_NAME
        && index == 0
        && expected == InterfaceType::Opaque.ptr()
    {
        return actual.is_object_pointer() || actual.array_length().is_some();
    }
    let integer = |ty: InterfaceType| {
        crate::kernel::MachineIntegerType::from_program_type(ty.to_kernel_type()).is_some()
    };
    if name != ResourceFact::ALLOCATION_RESOURCE_NAME && integer(actual) && integer(expected) {
        return implicitly_converts(actual, expected);
    }
    click_argument_types_compatible(actual, expected)
}

/// The type of a C fragment in a contract, once it reads only what `context`
/// has in scope and its pointer casts and accesses are typed.
fn infer_c_fragment_type(
    expression: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
    context: &str,
) -> Result<Option<InterfaceType>, ClickError> {
    if !variables.contains_key("result") && program_expression_uses_variable(expression, "result") {
        return Err(ClickError::new(format!(
            "`result` is not available in {context}"
        )));
    }
    validate_pointer_cast_operands(expression, variables, context)?;
    refuse_untyped_pointer_access(expression, variables, context)?;
    Ok(infer_program_expression_type(expression, variables))
}

pub(super) fn infer_contract_expression_type(
    expression: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<Option<InterfaceType>, ClickError> {
    if let Some(value_type) = deep_literal_add_type(expression) {
        return Ok(Some(value_type));
    }
    match expression {
        SyntaxTerm::MachineContext(InterfaceType::Parameter(_), _) => Ok(None),
        SyntaxTerm::MachineContext(ty, _) => {
            infer_scoped_spec_value_type(
                expression,
                variables,
                &BinderSet::new(),
                click_functions,
                context,
                false,
            )?;
            Ok(Some(*ty))
        }
        SyntaxTerm::IntegerContext(_) => Err(ClickError::new(
            "an Integer context is not a C scalar value",
        )),

        SyntaxTerm::Proposition(_) => Err(ClickError::new("a Prop is not a C scalar value")),
        SyntaxTerm::Resource(_) => Err(ClickError::new("a Resource descriptor is not a C value")),
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. }
        | SyntaxTerm::RegionResource { .. } => Ok(None),
        SyntaxTerm::Lambda { .. } => Err(ClickError::new(
            "a specification lambda is not a scalar value",
        )),
        SyntaxTerm::Apply { function, .. } => {
            if let SyntaxTerm::Binding(name) = function.as_ref()
                && let Some(ClickType::Function { result, .. }) =
                    callback_binding_type(name, click_functions)
            {
                return Ok(result.interface_type());
            }
            Ok(lambdas::application_result_type(function)
                .map_err(ClickError::new)?
                .interface_type())
        }

        SyntaxTerm::ResourceField(access) => match &access.click_type {
            Some(ClickType::Program(ty)) => Ok(Some(*ty)),
            Some(ClickType::Integer) => Ok(None),
            _ => Err(ClickError::new("expected a scalar resource field")),
        },
        SyntaxTerm::IntegerLiteral(value) => {
            let value = value.parse::<u64>().map_err(|_| {
                ClickError::new(format!(
                    "arbitrary Integer literal `{value}` needs Integer context"
                ))
            })?;
            Ok(Some(literal_interface_type(value)))
        }
        SyntaxTerm::Negate(inner) => {
            if let SyntaxTerm::IntegerLiteral(value) = inner.as_ref()
                && value
                    .parse::<u64>()
                    .is_ok_and(|value| value <= (i32::MAX as u64) + 1)
            {
                return Ok(Some(InterfaceType::Int32));
            }
            let ty = infer_contract_expression_type(inner, variables, click_functions, context)?;
            Ok(arithmetic_result_type(ty, ty))
        }
        SyntaxTerm::Package { .. }
        | SyntaxTerm::TypeOf(_)
        | SyntaxTerm::TypeValue(_)
        | SyntaxTerm::AlgebraicConstructor { .. }
        | SyntaxTerm::AlgebraicVariable { .. } => Err(ClickError::new(format!(
            "algebraic values are only valid in algebraic equality or as a `match` scrutinee in {context}"
        ))),
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            let SyntaxTerm::AlgebraicConstructor {
                variant, arguments, ..
            } = scrutinee.as_ref()
            else {
                return Ok(None);
            };
            let Some(arm) = arms.iter().find(|arm| &arm.variant == variant) else {
                return Ok(None);
            };
            let mut arm_variables = variables.clone();
            for (binding, argument) in arm.bindings.iter().zip(arguments) {
                if let Some(interface_type) =
                    infer_contract_expression_type(argument, variables, click_functions, context)?
                {
                    arm_variables.insert(binding.clone(), interface_type);
                }
            }
            infer_contract_expression_type(&arm.body, &arm_variables, click_functions, context)
        }
        SyntaxTerm::SequenceLiteral(_) | SyntaxTerm::SequenceConcat(_, _) => Err(ClickError::new(
            format!("sequence values are only valid as operands of `==` or `!=` in {context}"),
        )),
        SyntaxTerm::MemoryLoad { value_type, .. } => {
            Ok((*value_type != ProgramType::Void).then(|| InterfaceType::from(*value_type)))
        }
        // A cast of an operand with no C form, such as a recorded call
        // result, has no C operand to check here. A scalar cast has its
        // target's type; a pointer cast's operand checks need a C operand.
        SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::Cast(CastShape { target_type, .. }),
        } if crate::surface::lowering::contract_expression_as_program_expression(operand)
            .is_none() =>
        {
            if target_type.is_thin_pointer() {
                return Err(ClickError::new(format!(
                    "a pointer cast in {context} checks its operand as a C expression, and `{}` has none",
                    crate::surface::diagnostics::describe_contract_expression(operand)
                ))
                .with_kind(crate::surface::ClickErrorKind::Type));
            }
            Ok(expression_value_type(target_type))
        }
        SyntaxTerm::CUnary { operand, op } => {
            match crate::surface::lowering::contract_expression_as_program_expression(expression) {
                Some(lowered) => infer_c_fragment_type(&lowered, variables, context),
                // An operand with no C form, such as a pure value: a load has
                // the type it reads, and `byte_offset` its pointer operand's.
                None => match op {
                    CUnaryOp::Cast(shape) => Ok(expression_value_type(&shape.target_type)),
                    CUnaryOp::TypedLoad(shape) => Ok((shape.value_type != ProgramType::Void)
                        .then(|| InterfaceType::from(shape.value_type))),
                    CUnaryOp::PointerOffsetBytes(_) => {
                        infer_contract_expression_type(operand, variables, click_functions, context)
                    }
                    _ => Ok(None),
                },
            }
        }
        // A field of a C value with no fields, `x.a` for a `uint32 x`, is
        // no read at all; the front end leaves it as the load of `x`.
        SyntaxTerm::Field {
            base,
            field,
            field_type: None,
            ..
        } if let Some(base_type) =
            infer_contract_expression_type(base, variables, click_functions, context)?
            && base_type.is_c_arithmetic() =>
        {
            Err(ClickError::new(format!(
                "cannot read field `{field}` of `{}` in {context}: `{}` has no fields",
                crate::surface::diagnostics::describe_contract_expression(base),
                describe_interface_type(base_type),
            )))
        }
        SyntaxTerm::QualifiedC {
            lowered: expression,
            ..
        }
        | SyntaxTerm::ProgramExpression(expression)
        | SyntaxTerm::Field {
            lowered: expression,
            ..
        } => infer_c_fragment_type(expression, variables, context),
        SyntaxTerm::ArrayIndex { lowered, .. } => {
            if !variables.contains_key("result")
                && program_expression_uses_variable(lowered, "result")
            {
                return Err(ClickError::new(format!(
                    "`result` is not available in {context}"
                )));
            }
            refuse_untyped_pointer_access(lowered, variables, context)?;
            Ok(infer_program_expression_type(lowered, variables))
        }
        SyntaxTerm::Binding(name) => Ok(variables.get(name).copied()),
        // A source parameter supplies its own type, even under a lexical
        // binder or the contract return value of the same spelling. Other
        // C locals are resolved at the selected state during lowering.
        SyntaxTerm::ProgramBinding(name) => {
            Ok(variables.get(&qualified_program_name(name)).copied())
        }
        SyntaxTerm::ResourceCount(_) => Ok(Some(InterfaceType::Int32)),
        SyntaxTerm::ResourceWildcard => Err(ClickError::new(
            "`_` is only valid inside a `count(...)` resource pattern",
        )),
        SyntaxTerm::Old(expression)
        | SyntaxTerm::Exact(expression)
        | SyntaxTerm::At { expression, .. } => {
            infer_contract_expression_type(expression, variables, click_functions, context)
        }
        SyntaxTerm::Add(left, right) => {
            infer_add_expression_type(left, right, variables, click_functions, context)
        }
        SyntaxTerm::Subtract(left, right) => {
            infer_subtract_expression_type(left, right, variables, click_functions, context)
        }
        SyntaxTerm::Multiply(left, right) | SyntaxTerm::Divide(left, right) => {
            let (left_expression, right_expression) = (left, right);
            let left = infer_contract_expression_type(left, variables, click_functions, context)?;
            let right = infer_contract_expression_type(right, variables, click_functions, context)?;
            refuse_bool_arithmetic_operands(
                [(left_expression, left), (right_expression, right)],
                context,
            )?;
            Ok(arithmetic_result_type(left, right))
        }
        SyntaxTerm::Remainder(left, right)
        | SyntaxTerm::BitwiseAnd(left, right)
        | SyntaxTerm::BitwiseOr(left, right)
        | SyntaxTerm::BitwiseXor(left, right) => {
            let (left_expression, right_expression) = (left, right);
            let left = infer_contract_expression_type(left, variables, click_functions, context)?;
            let right = infer_contract_expression_type(right, variables, click_functions, context)?;
            refuse_bool_arithmetic_operands(
                [(left_expression, left), (right_expression, right)],
                context,
            )?;
            Ok(match (left, right) {
                (Some(left), Some(right)) if left.is_c_integer() && right.is_c_integer() => {
                    Some(scalar_arithmetic_result_type(left, right))
                }
                _ => None,
            })
        }
        SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::RustShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::RustShiftRight(left, right) => infer_contract_shift_type(
            left,
            right,
            variables,
            click_functions,
            context,
            matches!(
                expression,
                SyntaxTerm::RustShiftLeft(..) | SyntaxTerm::RustShiftRight(..)
            ),
        ),
        SyntaxTerm::BitwiseNot(expression) => {
            let operand = expression.as_ref();
            let expression =
                infer_contract_expression_type(expression, variables, click_functions, context)?;
            refuse_bool_arithmetic_operands(
                [(operand, expression), (operand, expression)],
                context,
            )?;
            Ok(expression
                .filter(|interface_type| interface_type.is_c_integer())
                .map(|interface_type| {
                    scalar_arithmetic_result_type(interface_type, interface_type)
                }))
        }
        SyntaxTerm::Index(base, index) => {
            let _ = infer_contract_expression_type(index, variables, click_functions, context)?;
            let base = infer_contract_expression_type(base, variables, click_functions, context)?;
            refuse_untyped_pointer_operands([base], context)?;
            Ok(base.and_then(InterfaceType::subscript_type))
        }
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => {
            let then_type =
                infer_contract_expression_type(then_branch, variables, click_functions, context)?;
            let else_type =
                infer_contract_expression_type(else_branch, variables, click_functions, context)?;
            Ok(match (then_type, else_type) {
                (Some(then_type), Some(else_type)) => conditional_scalar_type(then_type, else_type),
                (Some(interface_type), None) | (None, Some(interface_type)) => Some(interface_type),
                (None, None) => None,
            })
        }
        expression @ SyntaxTerm::RangeFold { .. } => Ok(
            match infer_spec_value_type(expression, variables, click_functions, context)? {
                SpecValueType::Scalar(Some(interface_type)) => Some(interface_type),
                SpecValueType::Integer
                | SpecValueType::Scalar(None)
                | SpecValueType::Sequence(_)
                | SpecValueType::Function(_)
                | SpecValueType::Proposition
                | SpecValueType::Algebraic(_) => None,
            },
        ),
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            let value_type = infer_spec_value_type(value, variables, click_functions, context)?;
            let substituted = checked_let_body(
                name,
                click_type.as_ref(),
                value,
                body,
                value_type,
                context,
                &mut |leaf| infer_spec_value_type(leaf, variables, click_functions, context),
            )?;
            infer_contract_expression_type(&substituted, variables, click_functions, context)
        }
        SyntaxTerm::MethodCall { method, .. } => Err(ClickError::new(format!(
            "{context}: the method `{method}` was not resolved by its receiver's type"
        ))),
        expression @ SyntaxTerm::Call { name, .. } if is_integer_truncation(name) => {
            infer_spec_value_type(expression, variables, click_functions, context)?;
            Ok(None)
        }
        SyntaxTerm::Call { name, arguments } if is_integer_conversion(name) => {
            let argument = integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
            if name == "to_integer" {
                if let SpecValueType::Algebraic(application) =
                    infer_spec_value_type(argument, variables, click_functions, context)?
                {
                    return if can_observe_algebraic_integer(&application) {
                        Ok(None)
                    } else {
                        Err(ClickError::new(
                            "to_integer expects a machine integer or Nat",
                        ))
                    };
                }
                if let Some(actual) =
                    infer_contract_expression_type(argument, variables, click_functions, context)?
                    && !can_check_integer_at_instantiation(actual)
                {
                    return Err(ClickError::new(
                        "to_integer expects a signed or unsigned machine integer",
                    ));
                }
                Ok(None)
            } else {
                // Integer parameter names are deliberately absent from this C
                // environment. The Integer-aware validator and kernel lowerer
                // check the argument; this helper supplies the C result type.
                Ok(integer_conversion_target(name))
            }
        }
        SyntaxTerm::Call { name, arguments } => {
            let Some(function) = click_functions.get(name) else {
                return Ok(None);
            };
            for (index, (parameter, argument)) in
                function.parameters.iter().zip(arguments).enumerate()
            {
                let Some(expected) = parameter.click_type().interface_type() else {
                    continue;
                };
                // The C null pointer constant types as any pointer parameter,
                // in a pure function exactly as in a resource argument.
                if crate::surface::lowering::argument_is_null_pointer_constant(argument, expected) {
                    continue;
                }
                if let Some(actual) =
                    infer_contract_expression_type(argument, variables, click_functions, context)?
                    && !click_types_compatible(actual, expected)
                {
                    return Err(ClickError::new(format!(
                        "function `{name}` argument {index} expects {}, got {} in {context}",
                        describe_interface_type(expected),
                        describe_interface_type(actual)
                    )));
                }
            }
            // A generic function's result over its own type parameter,
            // `as_ptr<T>(s: Slice<T>) -> T*` or `subslice<T>(..) ->
            // Slice<T>`, has a C type only at the instance the arguments
            // select, which the algebraic check infers; its declared `T*` or
            // `Slice<T>` is no C type of the call.
            let return_type = function.return_type.interface_type();
            if let Some(
                InterfaceType::Pointer(interned!(InterfaceType::Parameter(parameter)))
                | InterfaceType::Pointer(
                    interned!(InterfaceType::Slice(interned!(InterfaceType::Parameter(
                        parameter
                    )))),
                ),
            ) = &return_type
                && function
                    .type_parameters
                    .iter()
                    .any(|declared| declared == parameter.name())
            {
                return Ok(None);
            }
            Ok(return_type)
        }
    }
}

/// Struct casts recover the modeled object from an opaque `void *`.
/// Native byte-view casts retag scalar object pointers without changing
/// allocation identity, permissions, or initialized storage.
pub(in crate::surface) fn validate_void_pointer_cast_source(
    operand: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
    context: &str,
) -> Result<(), ClickError> {
    let actual = infer_program_expression_type(operand, variables);
    if actual.is_some_and(|ty| {
        !ty.is_object_pointer() && !matches!(ty, InterfaceType::Int64(_) | InterfaceType::UInt64(_))
    }) || matches!(operand, ProgramExpression::FunctionAddress(_))
    {
        return Err(ClickError::new(format!(
            "contract void-pointer cast in {context} expects an object pointer operand, got {actual:?}"
        )).with_kind(crate::surface::ClickErrorKind::Type));
    }
    Ok(())
}

fn validate_pointer_cast_operands(
    expression: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
    context: &str,
) -> Result<(), ClickError> {
    match expression {
        ProgramExpression::Cast {
            expression: operand,
            target_type,
            integer_mode,
            ..
        } => {
            if target_type.is_thin_pointer() {
                let actual = infer_program_expression_type(operand, variables);
                // Addressing an embedded record selects its nominal type
                // with its declared bounds. The containing record is the
                // base of that selection. A written cast uses Standard.
                if *integer_mode == crate::kernel::IntegerCastMode::PointerCoercion
                    && matches!(operand.as_ref(), ProgramExpression::Subobject { .. })
                    && matches!(target_type.pointee(), Some(ProgramType::Struct(_)))
                {
                    return validate_pointer_cast_operands(operand, variables, context);
                }
                // Array data projections retain the bounds. A flat C
                // subscript can cross multiple array layers, never a pointer.
                if *integer_mode == crate::kernel::IntegerCastMode::PointerCoercion
                    && let Some(row) = actual.and_then(InterfaceType::subscript_type)
                    && let Some(element) = target_type.pointee()
                    && [row.array_element_type(), row.array_leaf_type()]
                        .into_iter()
                        .flatten()
                        .any(|ty| ty.to_kernel_type() == element)
                {
                    return validate_pointer_cast_operands(operand, variables, context);
                }
                if !matches!(
                    target_type,
                    ProgramType::Pointer(interned!(ProgramType::Function(_)))
                ) && matches!(
                    actual,
                    Some(InterfaceType::Int64(_) | InterfaceType::UInt64(_))
                ) {
                    return validate_pointer_cast_operands(operand, variables, context);
                }
                if *target_type == ProgramType::Void.ptr() {
                    validate_void_pointer_cast_source(operand, variables, context)?;
                    return validate_pointer_cast_operands(operand, variables, context);
                }
                // A cast to Click's untyped `Pointer` keeps an object
                // pointer's value; it is no C conversion.
                if *target_type == ProgramType::Opaque.ptr() {
                    if actual.is_some_and(|ty| !ty.is_object_pointer())
                        || matches!(**operand, ProgramExpression::FunctionAddress(_))
                    {
                        return Err(ClickError::new(format!(
                            "a cast to `Pointer` in {context} expects an object pointer operand, got {actual:?}"
                        ))
                        .with_kind(crate::surface::ClickErrorKind::Type));
                    }
                    return validate_pointer_cast_operands(operand, variables, context);
                }
                if *target_type == ProgramType::UInt8.ptr() {
                    // A `void *` operand converts to the byte view as the C
                    // conversion does (C11 6.3.2.3p7).
                    // A `Pointer` operand keeps its value at the new type.
                    // An array, such as a by-value struct's byte carrier,
                    // converts to a pointer to its first element.
                    if actual.is_some()
                        && actual != Some(InterfaceType::Void.ptr())
                        && actual != Some(InterfaceType::Opaque.ptr())
                        && !actual.is_some_and(|ty| ty.array_length().is_some())
                        && !actual.is_some_and(|ty| {
                            ty.to_kernel_type()
                                .pointee_type()
                                .is_some_and(crate::languages::interface::permits_byte_view)
                        })
                    {
                        return Err(ClickError::new(format!(
                            "native byte-view cast in {context} expects a scalar object pointer operand, got {actual:?}"
                        )));
                    }
                    return validate_pointer_cast_operands(operand, variables, context);
                }
                // A `void *` operand recovers the object; a character
                // pointer operand recovers it from the byte view that
                // converting to a character pointer formed (C11 6.3.2.3p7).
                match actual {
                    None | Some(InterfaceType::Pointer(interned!(InterfaceType::Void))) => {}
                    // Click's untyped `Pointer` states no pointee; a cast
                    // gives it one and keeps the value.
                    Some(InterfaceType::Pointer(interned!(InterfaceType::Opaque))) => {}
                    Some(actual) if actual.to_kernel_type() == *target_type => {}
                    // A spec can state a range in scalar units starting
                    // at a record address. This explicit conversion changes
                    // the stride, never the effective type of the object.
                    Some(actual)
                        if matches!(
                            actual.pointee(),
                            Some(InterfaceType::Struct(_) | InterfaceType::Union(_))
                        ) && target_type
                            .pointee()
                            .is_some_and(ProgramType::is_numeric_scalar) => {}
                    Some(actual)
                        if matches!(
                            actual.to_kernel_type(),
                            ProgramType::Pointer(interned!(ProgramType::UInt8))
                                | ProgramType::Pointer(interned!(ProgramType::Int8))
                        ) => {}
                    Some(actual) => {
                        return Err(ClickError::new(format!(
                            "pointer cast in {context} expects a `void *` operand, got `{actual:?}`"
                        )));
                    }
                }
            }
            validate_pointer_cast_operands(operand, variables, context)
        }
        _ => crate::kernel::program_expression::try_for_each_child(expression, |child| {
            validate_pointer_cast_operands(child, variables, context)
        }),
    }
}

fn expression_value_type(target_type: &ProgramType) -> Option<InterfaceType> {
    (!matches!(target_type, ProgramType::Void | ProgramType::Array(..)))
        .then(|| InterfaceType::from(*target_type))
}

pub(in crate::surface) fn infer_program_expression_type(
    expression: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
) -> Option<InterfaceType> {
    match expression {
        ProgramExpression::Value(value) => match value.program_type() {
            ProgramType::Void => Some(InterfaceType::Void),
            ty if ty.is_thin_pointer() => None,
            ty => expression_value_type(&ty),
        },
        ProgramExpression::Variable(name) => match name {
            crate::kernel::BindingName::ReferenceCarrier(referent) => variables
                .get(name)
                .or_else(|| variables.get(referent.as_ref()))
                .copied(),
            crate::kernel::BindingName::Named(_) | crate::kernel::BindingName::Generated(_) => {
                variables.get(name).copied()
            }
            crate::kernel::BindingName::ContractResult => variables.get("result").copied(),
            crate::kernel::BindingName::ContractException => variables.get("exception").copied(),
            crate::kernel::BindingName::Local(_) | crate::kernel::BindingName::Static(_) => name
                .program_type()
                .and_then(|ty| expression_value_type(&ty)),
        },
        ProgramExpression::Cast {
            expression: _,
            target_type,
            ..
        } => expression_value_type(target_type),
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => {
            let _ = infer_program_expression_type(condition, variables)?;
            let then_type = infer_program_expression_type(then_branch, variables);
            let else_type = infer_program_expression_type(else_branch, variables);
            match (then_type, else_type) {
                (Some(left), Some(right)) => arithmetic_result_type(Some(left), Some(right)),
                _ => None,
            }
        }
        ProgramExpression::Pack { .. } => Some(InterfaceType::Parameter(
            crate::kernel::TypeParameterName::of(&crate::kernel::AlgebraicType::any()),
        )),
        ProgramExpression::EnumConstruct { enum_type, .. } => {
            Some(InterfaceType::Parameter(*enum_type))
        }
        // A field's type is its variant's declared field type.
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => match infer_program_expression_type(value, variables)? {
            InterfaceType::Parameter(enum_type) => enum_type
                .algebraic_type()
                .variant(variant)
                .and_then(|declared| declared.fields.get(*index))
                .and_then(|field| match field {
                    crate::kernel::AlgebraicValueType::Program(interface_type)
                    | crate::kernel::AlgebraicValueType::ObjectPointer(interface_type, _) => {
                        Some(InterfaceType::from(*interface_type))
                    }
                    _ => None,
                }),
            _ => None,
        },
        ProgramExpression::EnumIs { value, .. } => matches!(
            infer_program_expression_type(value, variables),
            Some(InterfaceType::Parameter(_))
        )
        .then_some(InterfaceType::Bool),
        // A slice's components and construction, typed as the spec
        // operations they evaluate as are (`design/rust-slice-values.md`).
        ProgramExpression::SliceLength(slice) => matches!(
            infer_program_expression_type(slice, variables),
            Some(InterfaceType::Pointer(interned!(
                InterfaceType::Slice(_) | InterfaceType::Str
            )))
        )
        .then_some(InterfaceType::UInt64(LongRank::Long)),
        ProgramExpression::SliceData(slice) => infer_program_expression_type(slice, variables)?
            .slice_element()
            .map(InterfaceType::ptr),
        ProgramExpression::SliceFromRawParts { data, .. } => {
            infer_program_expression_type(data, variables)?.widened()
        }
        ProgramExpression::Negate(expression) => arithmetic_result_type(
            Some(InterfaceType::Int32),
            infer_program_expression_type(expression, variables),
        ),
        ProgramExpression::FloatNegate(expression) => {
            infer_program_expression_type(expression, variables)
                .filter(|interface_type| type_is_float(*interface_type))
        }
        ProgramExpression::FloatClassification { expression, .. } => matches!(
            infer_program_expression_type(expression, variables),
            Some(InterfaceType::Float32 | InterfaceType::Float64)
        )
        .then_some(InterfaceType::Int32),
        ProgramExpression::AddressOf(_)
        | ProgramExpression::CheckedObjectAddress(_, _)
        | ProgramExpression::StringLiteral(_)
        | ProgramExpression::FunctionAddress(_)
        | ProgramExpression::StepResult { .. } => None,
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => {
            infer_program_expression_type(pointer, variables)
        }
        ProgramExpression::LessThan(_, _)
        | ProgramExpression::LessEqual(_, _)
        | ProgramExpression::GreaterThan(_, _)
        | ProgramExpression::GreaterEqual(_, _)
        | ProgramExpression::Equal(_, _)
        | ProgramExpression::NotEqual(_, _)
        | ProgramExpression::Not(_)
        | ProgramExpression::And(_, _)
        | ProgramExpression::Or(_, _) => Some(InterfaceType::Int32),
        ProgramExpression::Add(left, right) => infer_c_add_type(left, right, variables),
        ProgramExpression::Subtract(left, right) => infer_c_subtract_type(left, right, variables),
        ProgramExpression::Multiply(left, right) | ProgramExpression::Divide(left, right) => {
            let left = infer_program_expression_type(left, variables);
            let right = infer_program_expression_type(right, variables);
            arithmetic_result_type(left, right)
        }
        ProgramExpression::Remainder(left, right)
        | ProgramExpression::BitwiseAnd(left, right)
        | ProgramExpression::BitwiseOr(left, right)
        | ProgramExpression::BitwiseXor(left, right) => {
            let left = infer_program_expression_type(left, variables);
            let right = infer_program_expression_type(right, variables);
            match (left, right) {
                (Some(left), Some(right)) if left.is_c_integer() && right.is_c_integer() => {
                    Some(scalar_arithmetic_result_type(left, right))
                }
                _ => None,
            }
        }
        ProgramExpression::ShiftLeft(left, right) | ProgramExpression::ShiftRight(left, right) => {
            infer_c_shift_type(left, right, variables)
        }
        ProgramExpression::RustShiftLeft(left, right)
        | ProgramExpression::RustShiftRight(left, right) => {
            let left = infer_program_expression_type(left, variables)?;
            let right = infer_program_expression_type(right, variables)?;
            (left.is_c_integer() && right.is_c_integer()).then_some(left)
        }
        ProgramExpression::BitwiseNot(expression) => {
            infer_program_expression_type(expression, variables)
                .filter(|interface_type| interface_type.is_c_integer())
                .map(|interface_type| scalar_arithmetic_result_type(interface_type, interface_type))
        }
        ProgramExpression::Load(pointer) => infer_program_expression_type(pointer, variables)
            .and_then(InterfaceType::subscript_type),
        ProgramExpression::TypedLoad { value_type, .. } => {
            (*value_type != ProgramType::Void).then(|| InterfaceType::from(*value_type))
        }
        ProgramExpression::Index(base, _) => {
            infer_program_expression_type(base, variables).and_then(InterfaceType::subscript_type)
        }
    }
}

fn infer_add_expression_type(
    left: &SyntaxTerm,
    right: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<Option<InterfaceType>, ClickError> {
    let (left_expression, right_expression) = (left, right);
    let left = infer_contract_expression_type(left, variables, click_functions, context)?;
    let right = infer_contract_expression_type(right, variables, click_functions, context)?;
    refuse_bool_arithmetic_operands(
        [(left_expression, left), (right_expression, right)],
        context,
    )?;
    if let Some(stepped) = void_pointer_step_type(left, right, false) {
        return Ok(Some(stepped));
    }
    refuse_untyped_pointer_operands([left, right], context)?;
    Ok(pointer_arithmetic_type(left, right).or_else(|| arithmetic_result_type(left, right)))
}

fn infer_subtract_expression_type(
    left: &SyntaxTerm,
    right: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<Option<InterfaceType>, ClickError> {
    let (left_expression, right_expression) = (left, right);
    let left = infer_contract_expression_type(left, variables, click_functions, context)?;
    let right = infer_contract_expression_type(right, variables, click_functions, context)?;
    refuse_bool_arithmetic_operands(
        [(left_expression, left), (right_expression, right)],
        context,
    )?;
    if let Some(stepped) = void_pointer_step_type(left, right, true) {
        return Ok(Some(stepped));
    }
    refuse_untyped_pointer_operands([left, right], context)?;
    Ok(subtract_expression_type(left, right))
}

/// The spelling of a pointer type that states no pointee type: Click's
/// untyped `Pointer` and C's `void *`. A dereference, index or arithmetic
/// step through one has no type to read at or step by, and a spec does not
/// invent one.
pub(in crate::surface) fn pointee_less_pointer_spelling(
    pointer_type: crate::kernel::ProgramType,
) -> Option<&'static str> {
    match pointer_type {
        crate::kernel::ProgramType::Pointer(interned!(crate::kernel::ProgramType::Opaque)) => {
            Some("Pointer")
        }
        crate::kernel::ProgramType::Pointer(interned!(crate::kernel::ProgramType::Void)) => {
            Some("void *")
        }
        _ => None,
    }
}

/// The refusal of a dereference, index or arithmetic step through a pointer
/// spelled `spelling` by [`pointee_less_pointer_spelling`].
pub(in crate::surface) fn pointee_less_access_message(spelling: &str) -> String {
    format!("a `{spelling}` has no pointee type; cast it to a typed pointer or use `load<T>`")
}

/// The type of `q + k`, `k + q` or `q - k` for a `void *` `q` and a scalar
/// `k`: C steps a `void *` by one byte (the GNU extension Click's C side
/// follows), so a spec steps it the same way. A `Pointer` is not stepped;
/// its byte step is spelled `byte_offset`.
fn void_pointer_step_type(
    left: Option<InterfaceType>,
    right: Option<InterfaceType>,
    subtract: bool,
) -> Option<InterfaceType> {
    match (left?, right?) {
        (InterfaceType::Pointer(interned!(InterfaceType::Void)), offset)
            if offset.is_c_integer() =>
        {
            Some(InterfaceType::Void.ptr())
        }
        (offset, InterfaceType::Pointer(interned!(InterfaceType::Void)))
            if !subtract && offset.is_c_integer() =>
        {
            Some(InterfaceType::Void.ptr())
        }
        _ => None,
    }
}

/// Refuses an operand of a dereference, index or pointer arithmetic whose
/// type states no pointee type: Click's untyped `Pointer` or `void *`.
fn refuse_untyped_pointer_operands<const N: usize>(
    operands: [Option<InterfaceType>; N],
    context: &str,
) -> Result<(), ClickError> {
    if let Some(spelling) = operands
        .into_iter()
        .flatten()
        .find_map(|operand| pointee_less_pointer_spelling(operand.to_kernel_type()))
    {
        return Err(ClickError::new(format!(
            "{} in {context}",
            pointee_less_access_message(spelling)
        ))
        .with_kind(crate::surface::ClickErrorKind::Type));
    }
    Ok(())
}

/// Refuses `*q`, `q[i]`, `q + k` and `q - k` in a lowered C fragment when
/// `q` is a `Pointer` or `void *`, through the address operands of reads,
/// casts and byte offsets, where such a pointer is stepped or read through.
fn refuse_untyped_pointer_access(
    expression: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
    context: &str,
) -> Result<(), ClickError> {
    let operand_type =
        |operand: &ProgramExpression| infer_program_expression_type(operand, variables);
    match expression {
        ProgramExpression::Load(pointer) | ProgramExpression::Index(pointer, _) => {
            refuse_untyped_pointer_operands([operand_type(pointer)], context)?;
            refuse_untyped_pointer_access(pointer, variables, context)
        }
        ProgramExpression::Add(left, right) | ProgramExpression::Subtract(left, right) => {
            let subtract = matches!(expression, ProgramExpression::Subtract(..));
            if void_pointer_step_type(operand_type(left), operand_type(right), subtract).is_none() {
                refuse_untyped_pointer_operands(
                    [operand_type(left), operand_type(right)],
                    context,
                )?;
            }
            refuse_untyped_pointer_access(left, variables, context)?;
            refuse_untyped_pointer_access(right, variables, context)
        }
        ProgramExpression::TypedLoad { pointer, .. }
        | ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Cast {
            expression: pointer,
            ..
        } => refuse_untyped_pointer_access(pointer, variables, context),
        _ => Ok(()),
    }
}

fn infer_c_add_type(
    left: &ProgramExpression,
    right: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
) -> Option<InterfaceType> {
    let left = infer_program_expression_type(left, variables);
    let right = infer_program_expression_type(right, variables);
    pointer_arithmetic_type(left, right).or_else(|| arithmetic_result_type(left, right))
}

fn infer_c_subtract_type(
    left: &ProgramExpression,
    right: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
) -> Option<InterfaceType> {
    let left = infer_program_expression_type(left, variables);
    let right = infer_program_expression_type(right, variables);
    subtract_expression_type(left, right)
}

fn subtract_expression_type(
    left: Option<InterfaceType>,
    right: Option<InterfaceType>,
) -> Option<InterfaceType> {
    match (left, right) {
        (Some(left), Some(right)) if type_is_data_pointer(left) && right.is_c_integer() => {
            Some(left)
        }
        (Some(left), Some(right)) if type_is_data_pointer(left) && type_is_data_pointer(right) => {
            Some(InterfaceType::Int64(LongRank::Long))
        }
        _ => arithmetic_result_type(left, right),
    }
}

fn pointer_arithmetic_type(
    left: Option<InterfaceType>,
    right: Option<InterfaceType>,
) -> Option<InterfaceType> {
    match (left, right) {
        (Some(left), Some(right)) if type_is_data_pointer(left) && right.is_c_integer() => {
            Some(left)
        }
        (Some(left), Some(right)) if left.is_c_integer() && type_is_data_pointer(right) => {
            Some(right)
        }
        _ => None,
    }
}

pub(super) fn type_is_float(interface_type: InterfaceType) -> bool {
    matches!(
        interface_type,
        InterfaceType::Float32 | InterfaceType::Float64
    )
}

/// Result of ordinary arithmetic outside an explicit result context.
pub(in crate::surface) fn binary_result_type(
    expression: &SyntaxTerm,
    left: Option<InterfaceType>,
    right: Option<InterfaceType>,
) -> Option<InterfaceType> {
    match expression {
        SyntaxTerm::Add(..) => {
            pointer_arithmetic_type(left, right).or_else(|| arithmetic_result_type(left, right))
        }
        SyntaxTerm::Subtract(..) => subtract_expression_type(left, right),
        SyntaxTerm::ShiftLeft(..) | SyntaxTerm::ShiftRight(..) => {
            contract_shift_result_type(left, right, false)
        }
        SyntaxTerm::RustShiftLeft(..) | SyntaxTerm::RustShiftRight(..) => {
            contract_shift_result_type(left, right, true)
        }
        _ => arithmetic_result_type(left, right),
    }
}

/// The type of an `if` with branches of these types. Two integer types take
/// the one C's usual arithmetic conversions give them (C11 6.5.15p5), which
/// is the type lowering converts each branch to.
fn conditional_scalar_type(left: InterfaceType, right: InterfaceType) -> Option<InterfaceType> {
    let integer = |ty: InterfaceType| {
        crate::kernel::MachineIntegerType::from_program_type(ty.to_kernel_type()).is_some()
    };
    if left != right && integer(left) && integer(right) {
        arithmetic_result_type(Some(left), Some(right))
    } else {
        click_types_compatible(left, right).then_some(left)
    }
}

pub(in crate::surface) fn arithmetic_result_type(
    left: Option<InterfaceType>,
    right: Option<InterfaceType>,
) -> Option<InterfaceType> {
    match (left, right) {
        (Some(left), Some(right)) if left.is_c_arithmetic() && right.is_c_arithmetic() => {
            if matches!(left, InterfaceType::Float64) || matches!(right, InterfaceType::Float64) {
                Some(InterfaceType::Float64)
            } else if matches!(left, InterfaceType::Float32)
                || matches!(right, InterfaceType::Float32)
            {
                Some(InterfaceType::Float32)
            } else {
                Some(scalar_arithmetic_result_type(left, right))
            }
        }
        _ => None,
    }
}

fn infer_c_shift_type(
    left: &ProgramExpression,
    right: &ProgramExpression,
    variables: &BinderMap<InterfaceType>,
) -> Option<InterfaceType> {
    let left_type = infer_program_expression_type(left, variables)?;
    let right_type = infer_program_expression_type(right, variables)?;
    if !left_type.is_c_integer() || !right_type.is_c_integer() {
        return None;
    }
    Some(match left_type {
        InterfaceType::UInt64(rank) => InterfaceType::UInt64(rank),
        InterfaceType::Int64(rank) => InterfaceType::Int64(rank),
        InterfaceType::UInt32 => InterfaceType::UInt32,
        _ => InterfaceType::Int32,
    })
}

fn infer_contract_shift_type(
    left: &SyntaxTerm,
    right: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
    retain_operand_width: bool,
) -> Result<Option<InterfaceType>, ClickError> {
    let left_type = infer_contract_expression_type(left, variables, click_functions, context)?;
    let right_type = infer_contract_expression_type(right, variables, click_functions, context)?;
    Ok(contract_shift_result_type(
        left_type,
        right_type,
        retain_operand_width,
    ))
}

fn contract_shift_result_type(
    left_type: Option<InterfaceType>,
    right_type: Option<InterfaceType>,
    retain_operand_width: bool,
) -> Option<InterfaceType> {
    match (left_type, right_type) {
        (Some(left), Some(right)) if left.is_c_integer() && right.is_c_integer() => {
            if retain_operand_width {
                return Some(left);
            }
            Some(match left {
                InterfaceType::UInt64(rank) => InterfaceType::UInt64(rank),
                InterfaceType::Int64(rank) => InterfaceType::Int64(rank),
                InterfaceType::UInt32 => InterfaceType::UInt32,
                _ => InterfaceType::Int32,
            })
        }
        _ => None,
    }
}

fn scalar_arithmetic_result_type(left: InterfaceType, right: InterfaceType) -> InterfaceType {
    if matches!(left, InterfaceType::UInt64(_)) || matches!(right, InterfaceType::UInt64(_)) {
        InterfaceType::UInt64(LongRank::Long)
    } else if matches!(left, InterfaceType::Int64(_)) || matches!(right, InterfaceType::Int64(_)) {
        InterfaceType::Int64(LongRank::Long)
    } else if matches!(left, InterfaceType::UInt32) || matches!(right, InterfaceType::UInt32) {
        InterfaceType::UInt32
    } else {
        InterfaceType::Int32
    }
}

fn type_is_data_pointer(interface_type: InterfaceType) -> bool {
    interface_type.subscript_type().is_some_and(|t| {
        t.is_object_pointer()
            || crate::kernel::MachineIntegerType::from_program_type(t.to_kernel_type()).is_some()
    })
}

fn validate_contract_segment_expression_types(
    segment: &ContractSegment,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let _ = infer_contract_expression_type(
        &SyntaxTerm::ProgramExpression(segment.base.clone()),
        variables,
        click_functions,
        context,
    )?;
    // A range counts elements: its bounds are integers, never a pointer or
    // a float.
    for (which, bound) in [("start", &segment.start), ("end", &segment.end)] {
        let bound = SyntaxTerm::ProgramExpression(bound.clone());
        if let Some(bound_type) =
            infer_contract_expression_type(&bound, variables, click_functions, context)?
            && (bound_type.to_kernel_type().is_thin_pointer() || type_is_float(bound_type))
        {
            return Err(ClickError::new(format!(
                "the range {which} `{}` has type `{}`; a range bound counts elements and must be an integer, in {context}",
                crate::surface::diagnostics::describe_contract_expression(&bound),
                describe_interface_type(bound_type)
            ))
            .with_kind(crate::surface::ClickErrorKind::Type));
        }
    }
    Ok(())
}

/// Refuses `views q[a..b]` and `owns q[a..b]` for a `q` with no pointee type,
/// a `void *` or a `Pointer`: a range counts elements, so the range is not
/// read as cells of an invented type. A cast states the type:
/// `(q as (uint8 *))[0..n]`.
fn refuse_pointee_less_range(
    segment: &ContractSegment,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let ContractSegmentSurface::Range { base, .. } = &segment.surface else {
        return Ok(());
    };
    if let Ok(Some(base_type)) =
        infer_contract_expression_type(base, variables, click_functions, context)
        && let Some(spelling) = pointee_less_pointer_spelling(base_type.to_kernel_type())
    {
        return Err(ClickError::new(format!(
            "a `{spelling}` has no pointee type to count a range in; cast it to a typed pointer, as in `(q as (uint8 *))[0..n]`, in {context}"
        ))
        .with_kind(crate::surface::ClickErrorKind::Type));
    }
    Ok(())
}

pub(super) fn validate_resource_clause(
    resource: &ResourceClause,
    resources: &BTreeMap<String, usize>,
    recursive_resources: &BTreeSet<String>,
    click_functions: &BTreeMap<String, usize>,
    click_function_types: &BinderMap<ClickFunctionType>,
    variables: &BinderMap<InterfaceType>,
    context: &str,
) -> Result<(), ClickError> {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => {
            validate_proposition_expression_types(
                condition,
                variables,
                click_function_types,
                context,
            )?;
            validate_resource_clause(
                resource,
                resources,
                recursive_resources,
                click_functions,
                click_function_types,
                variables,
                context,
            )
        }
        // A step's produced instance carries no argument terms: the held
        // instance records the call's, checked against its declaration.
        ResourceClause::Named { binding, .. } if binding.from_call => Ok(()),
        ResourceClause::Named { resource, .. } => validate_resource_clause(
            resource,
            resources,
            recursive_resources,
            click_functions,
            click_function_types,
            variables,
            context,
        ),
        ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => {
            validate_contract_segment_expression_types(
                segment,
                variables,
                click_function_types,
                context,
            )?;
            refuse_pointee_less_range(segment, variables, click_function_types, context)
        }
        ResourceClause::MemoryAggregate { .. } => Ok(()),
        // The index binder is in scope only inside the clause; the resource
        // definition validation checks the clause with it bound.
        ResourceClause::Iterated(_) => Ok(()),
        ResourceClause::Quantified { quantity, resource } => {
            validate_contract_expression_calls(quantity, click_functions, context)?;
            let actual =
                infer_contract_expression_type(quantity, variables, click_function_types, context)?;
            if actual != Some(InterfaceType::Int32) {
                return Err(ClickError::new(format!(
                    "declared resource quantity must have type int32 in {context}"
                )));
            }
            if !matches!(
                resource.as_ref(),
                ResourceClause::Declared {
                    access: ResourceAccessMode::Own,
                    name,
                    ..
                } if name != ResourceFact::ALLOCATION_RESOURCE_NAME
            ) {
                return Err(ClickError::new(format!(
                    "symbolic quantities require an owned user-declared resource in {context}"
                )));
            }
            if let ResourceClause::Declared { name, .. } = resource.as_ref()
                && recursive_resources.contains(name)
            {
                return Err(ClickError::new(format!(
                    "symbolic quantities for recursive composite resource `{name}` are not supported in {context}"
                )));
            }
            validate_resource_clause(
                resource,
                resources,
                recursive_resources,
                click_functions,
                click_function_types,
                variables,
                context,
            )
        }
        ResourceClause::Declared {
            kind,
            name,
            arguments,
            parameter_types,
            type_schema: _,
            resource_type_arguments,
            resource_arguments,
            ..
        } => {
            for resource in resource_type_arguments {
                validate_resource_clause(
                    resource,
                    resources,
                    recursive_resources,
                    click_functions,
                    click_function_types,
                    variables,
                    context,
                )?;
            }
            // The runtime contributes this primitive locally. A user
            // declaration of the same spelling has its own checked kind.
            let arity = if *kind == crate::surface::ResourceKind::Completion {
                Some(&1)
            } else {
                resources.get(name)
            };
            let Some(arity) = arity else {
                return Err(ClickError::new(format!(
                    "unknown resource `{name}` in {context}{}",
                    crate::surface::validation::library_import_hint(name)
                )));
            };
            if *arity != arguments.len() + resource_arguments.len() {
                return Err(ClickError::new(format!(
                    "resource `{name}` expects {arity} argument(s), got {} in {context}",
                    arguments.len() + resource_arguments.len()
                )));
            }
            if parameter_types.len() != arguments.len() {
                return Err(ClickError::new(format!(
                    "resource `{name}` has malformed argument type metadata in {context}"
                )));
            }
            for (index, argument) in arguments.iter().enumerate() {
                // Declaration expansion permits wildcards only in a checked
                // authority pattern; they are not evaluated value arguments.
                if matches!(argument, SyntaxTerm::ResourceWildcard) {
                    continue;
                }
                validate_contract_expression_calls(argument, click_functions, context)?;
                if let Some(actual) = infer_contract_expression_type(
                    argument,
                    variables,
                    click_function_types,
                    context,
                )? {
                    check_resource_argument_type(
                        name,
                        index,
                        argument,
                        parameter_types[index],
                        actual,
                        context,
                    )?;
                }
            }
            Ok(())
        }
    }
}

pub(super) fn validate_predicate_calls_in_proposition(
    proposition: &SyntaxProposition,
    predicates: &BTreeMap<String, usize>,
    click_functions: &BTreeMap<String, usize>,
    context: &str,
) -> Result<(), ClickError> {
    validate_proposition_calls(
        proposition,
        click_functions,
        context,
        PredicateCalls::Declared(predicates),
    )
}

#[derive(Clone, Copy)]
enum PredicateCalls<'a> {
    Declared(&'a BTreeMap<String, usize>),
    ArgumentsOnly,
    IfCondition,
}

fn validate_proposition_calls(
    proposition: &SyntaxProposition,
    click_functions: &BTreeMap<String, usize>,
    context: &str,
    policy: PredicateCalls<'_>,
) -> Result<(), ClickError> {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        if let SyntaxProposition::PredicateCall { name, arguments } = proposition {
            match policy {
                PredicateCalls::IfCondition if name != "ieee_eq" => {
                    return Err(ClickError::new(format!(
                        "predicate call `{name}` is not supported in `if` expression condition in {context}"
                    )));
                }
                PredicateCalls::Declared(predicates) => {
                    validate_predicate_arity(name, arguments.len(), predicates, context)?
                }
                PredicateCalls::ArgumentsOnly | PredicateCalls::IfCondition => {}
            }
        }
        let first = pending.len();
        AnalysisInput::Proposition(proposition).try_for_each_child(|child| match child {
            AnalysisInput::Term(term) => {
                validate_contract_expression_calls(term, click_functions, context)
            }
            AnalysisInput::Resource(subject) => {
                validate_resource_subject_calls(subject, click_functions, context)
            }
            AnalysisInput::Proposition(prop) => {
                pending.push(prop);
                Ok(())
            }
        })?;
        pending[first..].reverse();
    }
    Ok(())
}

fn validate_predicate_arity(
    name: &str,
    arity_found: usize,
    predicates: &BTreeMap<String, usize>,
    context: &str,
) -> Result<(), ClickError> {
    if name == "held" {
        if arity_found != 1 {
            return Err(ClickError::new(format!(
                "held expects one mutex pointer in {context}, got {arity_found}"
            )));
        }
        return Ok(());
    }
    if name == "little_endian" {
        return if arity_found == 0 {
            Ok(())
        } else {
            Err(ClickError::new("little_endian expects no arguments"))
        };
    }
    if matches!(name, "same_allocation" | "ieee_eq") {
        if arity_found != 2 {
            let operands = if name == "same_allocation" {
                "two pointer arguments"
            } else {
                "two floating-point operands"
            };
            return Err(ClickError::new(format!(
                "{name} expects {operands} in {context}, got {arity_found}"
            )));
        }

        return Ok(());
    }
    let Some(arity) = predicates.get(name) else {
        return Err(ClickError::new(format!(
            "unknown predicate `{name}` in {context}{}",
            crate::surface::validation::library_import_hint(name)
        )));
    };
    if *arity != arity_found {
        return Err(ClickError::new(format!(
            "predicate `{name}` expects {arity} argument(s), got {arity_found} in {context}"
        )));
    }
    Ok(())
}

pub(super) fn validate_program_valued_function_folds(
    definition: &ClickFunctionDefinition,
    click_functions: &BinderMap<ClickFunctionType>,
) -> Result<(), ClickError> {
    let Some(body) = definition.body() else {
        return Ok(());
    };
    if !matches!(definition.return_type(), ClickType::Program(_))
        || !contains_scoped_expression_shape(body, ScopedExpressionShape::RangeFold)
    {
        return Ok(());
    }
    let variables = definition
        .parameters()
        .iter()
        .filter_map(|parameter| {
            parameter
                .click_type()
                .interface_type()
                .map(|ty| (parameter.name().to_string(), ty))
        })
        .collect();
    let integer_bindings = definition
        .parameters()
        .iter()
        .filter(|parameter| *parameter.click_type() == ClickType::Integer)
        .map(|parameter| parameter.name().to_string())
        .collect();
    infer_scoped_spec_value_type(
        body,
        &variables,
        &integer_bindings,
        click_functions,
        &format!("function `{}`", definition.name()),
        false,
    )?;
    Ok(())
}

pub(super) fn validate_click_function_expression(
    expression: &SyntaxTerm,
    click_functions: &BTreeMap<String, usize>,
    context: &str,
) -> Result<(), ClickError> {
    if contains_old_expression(expression) {
        return Err(ClickError::new(format!(
            "`old(...)` is not available inside {context}"
        )));
    }
    if contains_at_expression(expression) {
        return Err(ClickError::new(format!(
            "`at(...)` is not available inside {context}"
        )));
    }
    validate_contract_expression_calls(expression, click_functions, context)
}

pub(super) fn validate_contract_expression_calls(
    expression: &SyntaxTerm,
    click_functions: &BTreeMap<String, usize>,
    context: &str,
) -> Result<(), ClickError> {
    let validate =
        |child: &SyntaxTerm| validate_contract_expression_calls(child, click_functions, context);
    if deep_literal_add_type(expression).is_some() {
        return Ok(());
    }
    if let SyntaxTerm::Apply {
        function,
        arguments,
    } = expression
        && matches!(function.as_ref(), SyntaxTerm::Binding(_))
    {
        for argument in arguments {
            validate(argument)?;
        }
        return Ok(());
    }
    if let Some(reduced) = lambdas::reduce_head(expression).map_err(ClickError::new)? {
        if let SyntaxTerm::Let { value, .. } = expression {
            validate(value)?;
        }
        return validate(&reduced);
    }
    match expression {
        SyntaxTerm::Apply { .. } => Err(ClickError::new("application needs a concrete lambda")),

        SyntaxTerm::ResourceCount(resource) => match resource.as_ref() {
            ResourceClause::Declared { arguments, .. } => {
                for argument in arguments {
                    if !matches!(argument, SyntaxTerm::ResourceWildcard) {
                        validate(argument)?;
                    }
                }
                Ok(())
            }
            _ => Err(ClickError::new("`count(...)` expects a declared resource")),
        },
        SyntaxTerm::ResourceWildcard => Err(ClickError::new(
            "`_` is only valid inside a `count(...)` resource pattern",
        )),
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            validate_if_condition_proposition(condition, click_functions, context)?;
            validate(then_branch)?;
            validate(else_branch)
        }
        SyntaxTerm::MethodCall { method, .. } => Err(ClickError::new(format!(
            "the method `{method}` was not resolved by its receiver's type"
        ))),
        SyntaxTerm::Call { name, arguments } => {
            let builtin_arity =
                if is_integer_truncation(name) || name == crate::surface::WITH_ADDRESS {
                    Some(2)
                } else {
                    (is_integer_conversion(name) || name == "to_nat").then_some(1)
                };
            let Some(arity) = builtin_arity.as_ref().or_else(|| click_functions.get(name)) else {
                return Err(ClickError::new(format!(
                    "unknown function `{name}` in {context}{}",
                    crate::surface::validation::library_import_hint(name)
                )));
            };
            if *arity != arguments.len() {
                return Err(ClickError::new(format!(
                    "function `{name}` expects {arity} argument(s), got {} in {context}",
                    arguments.len()
                )));
            }
            arguments.iter().try_for_each(validate)
        }
        _ => AnalysisInput::Term(expression).try_for_each_child(|child| match child {
            AnalysisInput::Term(term) => validate(term),
            AnalysisInput::Proposition(prop) => validate_proposition_calls(
                prop,
                click_functions,
                context,
                PredicateCalls::ArgumentsOnly,
            ),
            AnalysisInput::Resource(subject) => {
                validate_resource_subject_calls(subject, click_functions, context)
            }
        }),
    }
}

fn validate_resource_subject_calls(
    resource: &ResourceSubject,
    click_functions: &BTreeMap<String, usize>,
    context: &str,
) -> Result<(), ClickError> {
    try_for_each_resource_input(resource, &mut |input| match input {
        ResourceInput::Expression(argument) => {
            validate_contract_expression_calls(argument, click_functions, context)
        }
        ResourceInput::Segment(_) => Ok(()),
    })
}

fn validate_if_condition_proposition(
    proposition: &SyntaxProposition,
    click_functions: &BTreeMap<String, usize>,
    context: &str,
) -> Result<(), ClickError> {
    validate_proposition_calls(
        proposition,
        click_functions,
        context,
        PredicateCalls::IfCondition,
    )
}

/// Retained declaration aliases must be typed even when no clause uses them.
/// Check their lexical value expression once, rather than once per clause.
pub(super) fn validate_declaration_lambda_bindings(
    ensures: &[EnsureClause],
    variables: &BinderMap<InterfaceType>,
    integer_bindings: &BinderSet,
    functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let Some(last) = ensures.last() else {
        return Ok(());
    };
    // Contract lets accumulate in source order; the last clause retains all
    // earlier aliases. Non-lambda declarations keep their existing checking.
    if !last
        .proof_bindings
        .iter()
        .any(|(_, _, value)| contains_scoped_expression_shape(value, ScopedExpressionShape::Lambda))
    {
        return Ok(());
    }
    let mut expression = SyntaxTerm::IntegerLiteral("0".into());
    for (name, click_type, value) in last.proof_bindings.iter().rev() {
        expression = SyntaxTerm::Let {
            name: name.clone().into(),
            click_type: click_type.clone(),
            value: Box::new(value.clone()),
            body: Box::new(expression),
        };
    }
    infer_scoped_spec_value_type(
        &expression,
        variables,
        integer_bindings,
        functions,
        context,
        false,
    )?;
    Ok(())
}

/// Check a lambda using only names mentioned by its body, never copying an
/// unrelated ambient typing environment. Reads are typed here; application
/// lowering checks their guards in the selected program state.
fn validate_lambda_value(
    parameters: &[(SurfaceBinder, ClickType)],
    result: &ClickType,
    body: &SyntaxTerm,
    variables: &BinderMap<InterfaceType>,
    integer_bindings: &BinderSet,
    functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    let supported = |ty: &ClickType| {
        *ty == ClickType::Integer
            || ty
                .interface_type()
                .is_some_and(InterfaceType::is_c_arithmetic)
    };
    if (!supported(result) && *result != ClickType::Proposition)
        || parameters.iter().any(|(_, ty)| !supported(ty))
    {
        return Err(ClickError::new(
            "lambda parameters and results currently require Integer or C scalar types",
        ));
    }
    lambdas::validate_body_state(body)?;
    let (mut local_variables, mut local_integers) =
        selected_scalar_scope(variables, integer_bindings, |names| {
            collect_contract_expression_referenced_bindings(body, names);
        });
    for (name, ty) in parameters {
        local_variables.remove(name);
        local_integers.remove(name);
        if *ty == ClickType::Integer {
            local_integers.insert(name.clone());
        } else if let Some(ty) = ty.interface_type() {
            local_variables.insert(name.clone(), ty);
        }
    }
    let mut actual = infer_scoped_spec_value_type(
        body,
        &local_variables,
        &local_integers,
        functions,
        context,
        *result == ClickType::Integer,
    )?;
    if !spec_value_matches_click_type(&actual, result)
        && let Some(narrow) =
            narrow_arithmetic_value_type(body, result, "lambda result", &mut |leaf| {
                infer_scoped_spec_value_type(
                    leaf,
                    &local_variables,
                    &local_integers,
                    functions,
                    context,
                    false,
                )
            })?
    {
        actual = narrow;
    }
    if !spec_value_matches_click_type(&actual, result)
        || (*result == ClickType::Program(InterfaceType::Bool)
            && actual != SpecValueType::Scalar(Some(InterfaceType::Bool)))
    {
        return Err(ClickError::new(format!(
            "lambda result expects {}, got {}",
            describe_click_type(result),
            describe_spec_value_type(&actual)
        )));
    }
    Ok(())
}

#[test]
fn deep_add_requires_more_than_128_additions_and_preserves_literal_widths() {
    let add = |left, value: &str| {
        SyntaxTerm::Add(
            Box::new(left),
            Box::new(SyntaxTerm::IntegerLiteral(value.into())),
        )
    };
    let shallow = (0..128).fold(SyntaxTerm::IntegerLiteral("1".into()), |sum, _| {
        add(sum, "1")
    });
    assert_eq!(deep_literal_add_type(&shallow), None);
    assert_eq!(
        deep_literal_add_type(&add(shallow.clone(), "2147483648")),
        Some(InterfaceType::Int64(LongRank::Long))
    );
    let oversized = add(shallow, "18446744073709551616");
    assert!(
        deep_add_operands(&oversized)
            .unwrap()
            .all(|term| matches!(term, SyntaxTerm::IntegerLiteral(_)))
    );
    assert_eq!(deep_literal_add_type(&oversized), None);
}

#[test]
fn scalar_inference_projects_abstract_types_inside_applications() {
    let carrier = |name| InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(name));
    let option = |item| {
        let mut ty = AlgebraicTypeApplication::concrete("Option");
        ty.arguments.push(item);
        ty
    };
    let t = scalar_inference_argument(SpecValueType::Scalar(Some(carrier("T")))).unwrap();
    let u = scalar_inference_argument(SpecValueType::Scalar(Some(carrier("U")))).unwrap();
    assert_eq!(t, ClickType::Parameter("T".into()));
    assert_ne!(t, u);
    let nested = |item| option(ClickType::Algebraic(option(item)));
    // A field read keeps the type of its declaration. Its scalar type
    // must also agree with a generic result before another call uses it.
    let declared = ClickType::Algebraic(nested(ClickType::Program(carrier("T"))));
    let field = SyntaxTerm::ResourceField(ResourceFieldAccess {
        owner: "before".into(),
        resource_name: "stack".into(),
        identity: InstanceId::from_variable(Variable(0)).into(),
        children: Vec::new(),
        field: "items".into(),
        field_index: 0,
        click_type: Some(declared.clone()),
        point_scope: PointScope::Lexical,
    });
    let inferred =
        infer_spec_value_type(&field, &BinderMap::new(), &BinderMap::new(), "field").unwrap();
    assert!(spec_value_matches_click_type(&inferred, &declared));
    assert!(!spec_value_matches_click_type(
        &inferred,
        &ClickType::Algebraic(nested(u.clone()))
    ));
    assert_eq!(inferred, SpecValueType::Algebraic(nested(t.clone())));
    assert_ne!(inferred, SpecValueType::Algebraic(nested(u)));
    assert_eq!(
        scalar_inference_argument(inferred),
        Some(ClickType::Algebraic(nested(t)))
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/validation/type_validation.rs");
}
