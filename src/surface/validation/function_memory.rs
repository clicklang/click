//! A memory-reading pure function is indexed by the states of its direct
//! array or slice parameters. Every read in its body must use one of those states.
//! An address unpacked from an algebraic value has no state of its own.

use super::*;

pub(super) fn validate_read_sources(
    definition: &ClickFunctionDefinition,
    functions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ClickError> {
    let Some(body) = definition.body() else {
        return Ok(());
    };
    let mut bindings = definition
        .parameters()
        .iter()
        .map(|parameter| {
            (
                parameter.name().to_string(),
                parameter_carries_click_memory_state(parameter),
            )
        })
        .collect();
    check_expression(body, &mut bindings, functions, independent).map_err(|()| {
        ClickError::new(format!(
            "pure function `{}` reads memory through a pointer not carried by its array parameter",
            definition.name()
        ))
        .with_kind(ClickErrorKind::Type)
    })
}

fn pointer_has_state(expression: &SyntaxTerm, bindings: &BinderMap<bool>) -> bool {
    match expression {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            bindings.get(name).copied().unwrap_or(false)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
            name.named_in(bindings).copied().unwrap_or(false)
        }
        SyntaxTerm::CUnary { operand, op } => {
            matches!(
                op,
                CUnaryOp::Cast(_) | CUnaryOp::PointerOffsetBytes(_) | CUnaryOp::Subobject { .. }
            ) && pointer_has_state(operand, bindings)
        }
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => pointer_has_state(inner, bindings),
        SyntaxTerm::Add(base, _) | SyntaxTerm::Subtract(base, _) => {
            pointer_has_state(base, bindings)
        }
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => pointer_has_state(then_branch, bindings) && pointer_has_state(else_branch, bindings),
        SyntaxTerm::Call { name, arguments }
            if (generic_instance_source_name(name) == crate::surface::RUST_SLICE_AS_PTR
                || generic_instance_source_name(name) == crate::surface::RUST_STR_AS_PTR)
                && arguments.len() == 1 =>
        {
            pointer_has_state(&arguments[0], bindings)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Cast { expression, .. })
        | SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
            pointer: expression,
            ..
        })
        | SyntaxTerm::ProgramExpression(ProgramExpression::Subobject {
            pointer: expression,
            ..
        })
        | SyntaxTerm::ProgramExpression(ProgramExpression::SliceData(expression)) => {
            program_pointer_has_state(expression, bindings)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(place)) => {
            program_pointer_has_state(place, bindings)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Index(base, _)) => {
            program_pointer_has_state(base, bindings)
        }
        _ => false,
    }
}

fn program_pointer_has_state(expression: &ProgramExpression, bindings: &BinderMap<bool>) -> bool {
    match expression {
        ProgramExpression::Variable(name) => name.named_in(bindings).copied().unwrap_or(false),
        ProgramExpression::Cast { expression, .. }
        | ProgramExpression::PointerOffsetBytes {
            pointer: expression,
            ..
        }
        | ProgramExpression::Subobject {
            pointer: expression,
            ..
        }
        | ProgramExpression::SliceData(expression) => {
            program_pointer_has_state(expression, bindings)
        }
        ProgramExpression::AddressOf(place) => match place.as_ref() {
            ProgramExpression::Index(base, _) => program_pointer_has_state(base, bindings),
            _ => false,
        },
        ProgramExpression::Index(base, _) => program_pointer_has_state(base, bindings),
        _ => false,
    }
}

fn check_program_expression(
    expression: &ProgramExpression,
    bindings: &BinderMap<bool>,
) -> Result<(), ()> {
    match expression {
        ProgramExpression::Load(pointer) | ProgramExpression::TypedLoad { pointer, .. } => {
            if !program_pointer_has_state(pointer, bindings) {
                return Err(());
            }
            check_program_expression(pointer, bindings)
        }
        ProgramExpression::Index(base, index) => {
            check_program_expression(base, bindings)?;
            check_program_expression(index, bindings)
        }
        ProgramExpression::Cast {
            expression: operand,
            ..
        }
        | ProgramExpression::PointerOffsetBytes {
            pointer: operand, ..
        }
        | ProgramExpression::Subobject {
            pointer: operand, ..
        }
        | ProgramExpression::AddressOf(operand)
        | ProgramExpression::SliceData(operand)
        | ProgramExpression::SliceLength(operand) => check_program_expression(operand, bindings),
        _ if program_expression_reads_no_memory(expression) => Ok(()),
        _ => Err(()),
    }
}

fn restore(bindings: &mut BinderMap<bool>, name: &SurfaceBinder, previous: Option<bool>) {
    if let Some(value) = previous {
        bindings.insert(name, value);
    } else {
        bindings.remove(name);
    }
}

fn check_resource_count(
    resource: &ResourceClause,
    bindings: &mut BinderMap<bool>,
    functions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ()> {
    let ResourceClause::Declared {
        arguments,
        resource_type_arguments,
        ..
    } = resource
    else {
        return Err(());
    };
    for argument in arguments {
        check_expression(argument, bindings, functions, independent)?;
    }
    for argument in resource_type_arguments {
        check_resource_count(argument, bindings, functions, independent)?;
    }
    Ok(())
}

fn check_expression(
    expression: &SyntaxTerm,
    bindings: &mut BinderMap<bool>,
    functions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ()> {
    let check = |expression: &SyntaxTerm, bindings: &mut BinderMap<bool>| {
        check_expression(expression, bindings, functions, independent)
    };
    match expression {
        SyntaxTerm::Index(base, index) => {
            if !pointer_has_state(base, bindings) {
                return Err(());
            }
            check(base, bindings)?;
            check(index, bindings)?;
        }
        SyntaxTerm::ArrayIndex { base, indexes, .. } => {
            if !pointer_has_state(base, bindings) {
                return Err(());
            }
            check(base, bindings)?;
            for index in indexes {
                check(index, bindings)?;
            }
        }
        SyntaxTerm::MemoryLoad { pointer, .. } => {
            if !pointer_has_state(pointer, bindings) {
                return Err(());
            }
            check(pointer, bindings)?;
        }
        SyntaxTerm::CUnary { operand, op } => {
            if matches!(op, CUnaryOp::Load | CUnaryOp::TypedLoad(_))
                && !pointer_has_state(operand, bindings)
            {
                return Err(());
            }
            if matches!(op, CUnaryOp::AddressOf { .. }) {
                match operand.as_ref() {
                    SyntaxTerm::Index(base, index) => {
                        check(base, bindings)?;
                        check(index, bindings)?;
                    }
                    SyntaxTerm::Field { base, .. } => check(base, bindings)?,
                    other => check(other, bindings)?,
                }
            } else {
                check(operand, bindings)?;
            }
        }
        SyntaxTerm::Field { base, .. } => {
            if !pointer_has_state(base, bindings) {
                return Err(());
            }
            check(base, bindings)?;
        }
        SyntaxTerm::Call { name, arguments } => {
            if !independent.contains(generic_instance_source_name(name))
                && let Some(callee) = functions.get(generic_instance_source_name(name))
            {
                for (parameter, argument) in callee.parameters().iter().zip(arguments) {
                    if parameter_carries_click_memory_state(parameter)
                        && !pointer_has_state(argument, bindings)
                    {
                        return Err(());
                    }
                }
            }
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            check(scrutinee, bindings)?;
            for arm in arms {
                let mut previous = Vec::new();
                for name in &arm.bindings {
                    previous.push((name, bindings.insert(name.clone(), false)));
                }
                let result = check(&arm.body, bindings);
                for (name, value) in previous.into_iter().rev() {
                    restore(bindings, name, value);
                }
                result?;
            }
        }
        SyntaxTerm::Let {
            name, value, body, ..
        } => {
            check(value, bindings)?;
            let origin = pointer_has_state(value, bindings);
            let previous = bindings.insert(name.clone(), origin);
            let result = check(body, bindings);
            restore(bindings, name, previous);
            result?;
        }
        SyntaxTerm::Lambda {
            parameters, body, ..
        } => {
            let mut previous = Vec::new();
            for (name, _) in parameters {
                previous.push((name, bindings.insert(name.clone(), false)));
            }
            let result = check(body, bindings);
            for (name, value) in previous.into_iter().rev() {
                restore(bindings, name, value);
            }
            result?;
        }
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            for value in [start, end, initial] {
                check(value, bindings)?;
            }
            let old_accumulator = bindings.insert(accumulator.clone(), false);
            let old_item = bindings.insert(item.clone(), false);
            let result = check(body, bindings);
            restore(bindings, item, old_item);
            restore(bindings, accumulator, old_accumulator);
            result?;
        }
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            check_proposition(condition, bindings, functions, independent)?;
            check(then_branch, bindings)?;
            check(else_branch, bindings)?;
        }
        SyntaxTerm::Proposition(proposition) => {
            check_proposition(proposition, bindings, functions, independent)?;
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            check(function, bindings)?;
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::MethodCall {
            receiver,
            arguments,
            ..
        } => {
            check(receiver, bindings)?;
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::AlgebraicConstructor { arguments, .. }
        | SyntaxTerm::SequenceLiteral(arguments) => {
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxTerm::MachineContext(_, inner)
        | SyntaxTerm::IntegerContext(inner)
        | SyntaxTerm::Negate(inner)
        | SyntaxTerm::BitwiseNot(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Package { operand: inner, .. }
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => check(inner, bindings)?,
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right)
        | SyntaxTerm::Divide(left, right)
        | SyntaxTerm::Remainder(left, right)
        | SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::RustShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::RustShiftRight(left, right)
        | SyntaxTerm::BitwiseAnd(left, right)
        | SyntaxTerm::BitwiseOr(left, right)
        | SyntaxTerm::BitwiseXor(left, right)
        | SyntaxTerm::SequenceConcat(left, right) => {
            check(left, bindings)?;
            check(right, bindings)?;
        }
        SyntaxTerm::ProgramExpression(value) => {
            check_program_expression(value, bindings)?;
        }
        SyntaxTerm::ResourceCount(resource) => {
            check_resource_count(resource, bindings, functions, independent)?;
        }
        SyntaxTerm::QualifiedC { .. }
        | SyntaxTerm::ResourceField(_)
        | SyntaxTerm::Resource(_)
        | SyntaxTerm::ResourceWildcard
        | SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => return Err(()),
        SyntaxTerm::TypeValue(_)
        | SyntaxTerm::TypeOf(_)
        | SyntaxTerm::IntegerLiteral(_)
        | SyntaxTerm::AlgebraicVariable { .. }
        | SyntaxTerm::Binding(_)
        | SyntaxTerm::ProgramBinding(_) => {}
    }
    Ok(())
}

fn check_proposition(
    proposition: &SyntaxProposition,
    bindings: &mut BinderMap<bool>,
    functions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ()> {
    let check = |expression: &SyntaxTerm, bindings: &mut BinderMap<bool>| {
        check_expression(expression, bindings, functions, independent)
    };
    match proposition {
        SyntaxProposition::Value(value) => check(value, bindings)?,
        SyntaxProposition::Comparison { left, right, .. } => {
            check(left, bindings)?;
            check(right, bindings)?;
        }
        SyntaxProposition::FloatClassification { expression, .. }
        | SyntaxProposition::Defined { expression }
        | SyntaxProposition::IsA {
            pointer: expression,
            ..
        } => check(expression, bindings)?,
        SyntaxProposition::PredicateCall { name, arguments } if name == "ieee_eq" => {
            for argument in arguments {
                check(argument, bindings)?;
            }
        }
        SyntaxProposition::PredicateCall { .. } => return Err(()),
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            check_proposition(left, bindings, functions, independent)?;
            check_proposition(right, bindings, functions, independent)?;
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::At {
            proposition: body, ..
        } => {
            check_proposition(body, bindings, functions, independent)?;
        }
        SyntaxProposition::ForAll { name, body, .. }
        | SyntaxProposition::Exists { name, body, .. } => {
            let previous = bindings.insert(name.clone(), false);
            let result = check_proposition(body, bindings, functions, independent);
            restore(bindings, name, previous);
            result?;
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
            check(start, bindings)?;
            check(end, bindings)?;
            let previous = bindings.insert(item.clone(), false);
            let result = check_proposition(body, bindings, functions, independent);
            restore(bindings, item, previous);
            result?;
        }
        SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Loadable { .. } => return Err(()),
    }
    Ok(())
}
