use super::*;
use crate::surface::lowering::{StatementClause, StatementParameters};
mod shared_entry_reads;
pub(in crate::surface) use shared_entry_reads::{
    refuse_shared_entry_reads, resources_acquiring_shared_memory,
};

#[cfg(test)]
use crate::kernel::{CompareRelation, MachineIntegerType};
use std::collections::HashSet;

#[cfg(test)]
thread_local! {
    static DEFINITION_VALIDATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static RESOURCE_SCALAR_INSTANTIATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static RESOURCE_FACT_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many times this thread has validated a file's definitions. Each
/// validation re-checks the whole standard library.
#[cfg(test)]
pub(in crate::surface) fn definition_validations() -> usize {
    DEFINITION_VALIDATIONS.with(std::cell::Cell::get)
}

/// Count the work inside a resource body, including when checked as an import.
#[cfg(test)]
pub(in crate::surface) fn resource_fact_checks() -> usize {
    RESOURCE_FACT_CHECKS.with(std::cell::Cell::get)
}

pub(super) fn function_type(definition: &ClickFunctionDefinition) -> ClickFunctionType {
    ClickFunctionType {
        value_parameter: false,
        type_parameters: definition.type_parameters().to_vec(),
        type_bounds: definition.type_bounds.clone(),
        parameters: definition
            .parameters()
            .iter()
            .map(|parameter| ClickFunctionParameterType {
                click_type: parameter.click_type().clone(),
            })
            .collect(),
        return_type: definition.return_type().clone(),
    }
}

// Proof arguments need the same checks as declaration lambdas even if a
// theorem never applies its parameter. Select only names in this argument.
pub(in crate::surface) fn validate_theorem_callback(
    argument: &SyntaxTerm,
    values: &ProgramValueBindings,
    integers: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    definitions: &ClickFunctionEnvironment,
) -> Result<(), String> {
    let value = lambdas::reduce_head_fully(argument)?;
    let mut variables = BinderMap::new();
    let mut integer_bindings = BinderSet::new();
    for name in crate::surface::lowering::contract_expression_referenced_names(&value) {
        if let Some(ty) = values
            .get_retained(&name)
            .and_then(|v| generics::click_type_from_stored_value(v).interface_type())
        {
            variables.insert(name.clone(), ty);
        }
        if integers.get(&name).is_some() {
            integer_bindings.insert(name);
        }
    }
    let mut calls = BTreeSet::new();
    collect_click_function_calls(&value, &mut calls);
    let mut functions = BinderMap::new();
    for name in calls {
        if let Some(definition) = definitions.get(&name) {
            functions.insert(name, function_type(definition));
        }
    }
    infer_scoped_spec_value_type(
        &value,
        &variables,
        &integer_bindings,
        &functions,
        "theorem callback",
        false,
    )
    .map(|_| ())
    .map_err(|error| error.message)
}

pub(in crate::surface) fn validate_click_definitions(file: &ClickFile) -> Result<(), ClickError> {
    validate_module_definitions(file, file)
}

/// Names, signatures, and link conflicts belong to the entire visible file.
/// Only local bodies need checking against that environment. User imports
/// have already passed this operation in their own scope. The built-in
/// library is expanded separately and still participates in body checks.
pub(in crate::surface) fn validate_module_definitions(
    file: &ClickFile,
    local: &ClickFile,
) -> Result<(), ClickError> {
    #[cfg(test)]
    DEFINITION_VALIDATIONS.with(|count| count.set(count.get() + 1));
    // A failure before the first declaration belongs to none of them.
    crate::surface::clear_ambient_proof_source();
    let algebraic_types = combined_algebraic_type_definitions(file)?;
    let datatypes = validate_algebraic_type_declarations(&algebraic_types)?;
    bounds::check_parents(file, local, &datatypes)?;
    reject_unimported_library_citations(file, local)?;
    let library = &file_library(file)?.file;
    let bodies = [library, local];
    let predicate_definitions = combined_predicate_definitions(file)?;
    let click_function_definitions = combined_click_function_definitions(file)?;
    let resource_definitions = library
        .resource_definitions()
        .iter()
        .chain(file.resource_definitions());
    let theorem_definitions = combined_theorem_definitions(file)?;

    let mut declarations = DeclarationTable::default();
    for definition in bodies
        .into_iter()
        .flat_map(ClickFile::predicate_definitions)
    {
        crate::surface::enter_ambient_declaration(definition.name());
        let Some(body) = definition.body() else {
            continue;
        };
        if proposition_contains_resource_count(body) {
            return Err(ClickError::new(format!(
                "predicate `{}` cannot read a resource count. Pass `count(...)` as an explicit `int32` argument at the call site",
                definition.name()
            )));
        }
        reject_held_outside_execution(body, &format!("predicate `{}`", definition.name()))?;
    }
    // The value of an application is fixed by its arguments. A population is
    // not one of them, so a body that reads its size would be one term with
    // a different value after each `create` and `destroy`.
    for definition in bodies
        .into_iter()
        .flat_map(ClickFile::click_function_definitions)
    {
        crate::surface::enter_ambient_declaration(definition.name());
        if definition
            .body()
            .is_some_and(expression_contains_resource_count)
        {
            return Err(ClickError::new(format!(
                "function `{}` cannot read a resource count. Pass `count(...)` as an explicit `int32` argument at the call site",
                definition.name()
            )));
        }
    }
    let mut click_function_types = BinderMap::new();
    for definition in &predicate_definitions {
        crate::surface::enter_ambient_declaration(definition.name());
        declarations.declare_predicate(definition)?;
        if definition.body().is_none() {
            click_function_types.insert(
                definition.name().to_owned(),
                function_type(&definition.opaque_observation()),
            );
        }
    }

    let mut contracts = BinderMap::new();
    for definition in file.contract_definitions() {
        crate::surface::enter_ambient_declaration(definition.name());
        // A contract proposition takes the function value, then one value
        // per value parameter.
        declarations.declare(
            DeclarationKind::Contract,
            definition.name(),
            1 + definition.value_parameters().len(),
        )?;
        contracts.insert(
            definition.name().to_string(),
            (definition.function_pointer_type(), definition),
        );
    }

    for definition in &click_function_definitions {
        crate::surface::enter_ambient_declaration(definition.name());
        if let ClickType::Program(ty) = definition.return_type()
            && ty.is_slice_pointer()
        {
            crate::surface::diagnostics::record_slice_result_function(
                definition.name(),
                ty.to_kernel_type(),
            );
        }
        declarations.declare(
            DeclarationKind::Function,
            definition.name(),
            definition.parameters().len(),
        )?;
        click_function_types.insert(definition.name().to_string(), function_type(definition));
    }
    let predicate_definition_map = predicate_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    bounds::validate_predicates(file, local, &predicate_definition_map)?;
    let resource_definition_map = resource_definitions
        .clone()
        .map(|definition| (definition.name(), definition))
        .collect();
    validate_algebraic_type_uses(
        &file.bounds,
        local,
        library,
        &algebraic_types,
        &datatypes,
        &predicate_definition_map,
        &resource_definition_map,
        &mut click_function_types,
    )?;

    for definition in resource_definitions.clone() {
        crate::surface::enter_ambient_declaration(definition.name());
        declarations.declare(
            DeclarationKind::Resource,
            definition.name(),
            definition.parameters().len() + definition.resource_parameters().len(),
        )?;
    }

    let recursive_resources = resource_definitions
        .filter(|definition| {
            definition.composite_body().is_some_and(|body| {
                body.contains().iter().any(|resource| {
                    declared_composite_resource_name(resource) == Some(definition.name())
                })
            })
        })
        .map(|definition| definition.name().to_string())
        .collect::<BTreeSet<_>>();

    for definition in &theorem_definitions {
        crate::surface::enter_ambient_declaration(definition.name());
        declarations.declare(
            DeclarationKind::Theorem,
            definition.name(),
            definition.parameters().len(),
        )?;
    }
    let predicates = declarations.arities(DeclarationKind::Predicate);
    let click_functions = declarations.arities(DeclarationKind::Function);
    let resources = declarations.arities(DeclarationKind::Resource);
    let theorems = declarations.arities(DeclarationKind::Theorem);
    let mut proposition_calls = predicates.clone();
    proposition_calls.insert("same_allocation".to_string(), 2);
    proposition_calls.insert("ieee_eq".to_string(), 2);
    proposition_calls.insert("little_endian".to_string(), 0);
    proposition_calls.insert("held".to_string(), 1);
    proposition_calls.extend(
        declarations
            .arities(DeclarationKind::Contract)
            .iter()
            .map(|(name, arity)| (name.clone(), *arity)),
    );

    let click_function_definition_map = click_function_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    let predicate_environment = PredicateEnvironment::new(&predicate_definitions)
        .with_contracts(file.contract_definitions(), &file.program_function_names);
    let function_bodies = bodies
        .into_iter()
        .flat_map(ClickFile::click_function_definitions);
    let (click_function_environment, pointer_type_error) =
        ClickFunctionEnvironment::from_declarations(
            &click_function_definitions,
            &algebraic_types,
            function_bodies.clone(),
        );
    let click_function_environment = click_function_environment.with_bounds(file);

    for definition in bodies.into_iter().flat_map(ClickFile::resource_definitions) {
        crate::surface::enter_ambient_declaration(definition.name());
        validate_resource_definition(
            definition,
            &resource_definition_map,
            resources,
            &recursive_resources,
            &proposition_calls,
            &contracts,
            click_functions,
            &click_function_types,
            &predicate_definition_map,
            &click_function_definition_map,
            SpecDefinitions {
                type_bounds: file.bounds.resource_scope(definition.name()),
                ..SpecDefinitions::of_file(
                    &predicate_environment,
                    &click_function_environment,
                    &file.record_sizes,
                )
            },
        )?;
    }
    // A containment cycle cannot cross an acyclic file import.
    reject_composite_resource_cycles(bodies.into_iter().flat_map(ClickFile::resource_definitions))?;

    for definition in bodies
        .into_iter()
        .flat_map(ClickFile::predicate_definitions)
    {
        crate::surface::enter_ambient_declaration(definition.name());
        let Some(body) = definition.body() else {
            continue;
        };
        let variables = definition
            .parameters()
            .iter()
            .filter_map(|parameter| {
                parameter
                    .click_type()
                    .interface_type()
                    .map(|interface_type| (parameter.name().to_string(), interface_type))
            })
            .collect();
        validate_predicate_calls_in_proposition(
            body,
            &proposition_calls,
            click_functions,
            &format!("predicate `{}`", definition.name()),
        )?;
        validate_contract_applications_in_proposition(
            body,
            &contracts,
            &variables,
            &click_function_types,
            &format!("predicate `{}`", definition.name()),
        )?;
    }

    // An instance can implement an imported slot using a helper from
    // another module. Include those edges in the predicate cycle check.
    let predicate_calls = if local.bounds.has_predicate_instances() || local.bounds.has_laws() {
        reject_predicate_cycles(predicate_definitions.iter(), &file.bounds)?
    } else {
        reject_predicate_cycles(
            bodies
                .into_iter()
                .flat_map(ClickFile::predicate_definitions),
            &file.bounds,
        )?
    };

    // Only an array-reference argument can distinguish applications at
    // different memory states. Pointers nested in algebraic values carry
    // just their address and provenance, even when a match extracts them.
    let independent =
        memory_independent_click_functions(&click_function_definitions, MemoryScan::Reads);
    bounds::validate_functions(file, local, &click_function_definition_map, &independent)?;
    let mut function_calls = BTreeMap::new();
    for definition in function_bodies.clone() {
        crate::surface::enter_ambient_declaration(definition.name());
        let Some(body) = definition.body() else {
            function_calls.insert(definition.name().to_string(), BTreeSet::new());
            continue;
        };
        validate_click_function_expression(
            body,
            click_functions,
            &format!("function `{}`", definition.name()),
        )?;
        with_function_parameter_types(
            definition.parameters(),
            &mut click_function_types,
            |types| validate_program_valued_function_folds(definition, types),
        )?;
        if !definition
            .parameters()
            .iter()
            .any(parameter_carries_click_memory_state)
            && !independent.contains(definition.name())
        {
            return Err(ClickError::new(format!(
                "pure function `{}` reads memory without a pointer or array parameter; pass the pointer directly or read the returned pointer in the contract",
                definition.name()
            )).with_kind(ClickErrorKind::Type));
        }
        function_memory::validate_read_sources(
            definition,
            &click_function_definition_map,
            &independent,
        )?;
        let mut calls = BTreeSet::new();
        collect_click_function_calls(body, &mut calls);
        // A predicate member can have a Boolean value in a proposition
        // (for example in a match arm). It remains a predicate. Letting a
        // total function invoke one would hide both state observations and
        // cycles through that function from predicate checking.
        if let Some(name) = calls
            .iter()
            .find(|name| predicate_definition_map.contains_key(name.as_str()))
        {
            return Err(ClickError::new(format!(
                "function `{}` cannot call predicate `{name}`",
                definition.name()
            ))
            .with_kind(ClickErrorKind::Type));
        }
        function_calls.insert(definition.name().to_string(), calls);
    }
    if !local.bounds.instances.is_empty() {
        bounds::check_implementation_cycles(&file.bounds, &click_function_definition_map)?;
    }
    // A recursive component cannot cross the acyclic import boundary.
    validate_well_founded_click_recursion(function_bodies, &function_calls, &algebraic_types)?;

    if let Some((name, error)) = pointer_type_error {
        crate::surface::enter_ambient_declaration(&name);
        return Err(ClickError::new(error));
    }

    for theorem in bodies.into_iter().flat_map(ClickFile::theorem_definitions) {
        crate::surface::enter_ambient_declaration(theorem.name());
        with_function_parameter_types(theorem.parameters(), &mut click_function_types, |types| {
            validate_theorem_definition(
                theorem,
                &proposition_calls,
                &contracts,
                click_functions,
                types,
            )
        })?;
    }

    bounds::validate_laws(
        file,
        local,
        SpecDefinitions::of_file(
            &predicate_environment,
            &click_function_environment,
            &file.record_sizes,
        ),
        &independent,
        predicate_calls,
        theorem_definitions.iter(),
    )?;

    let user_click_functions = file
        .click_function_definitions()
        .iter()
        .map(|definition| definition.name())
        .collect::<BTreeSet<_>>();

    let mut function_specs = BTreeSet::new();
    for definition in local
        .contract_definitions()
        .iter()
        .chain(local.override_contracts.values())
    {
        crate::surface::enter_ambient_declaration(definition.name());
        refuse_a_borrow_spelled_as_two_transfers(definition.function_block())?;
        let variables =
            function_signature_type_environment(definition.function_block().signature(), false);
        for parameter in definition.proof_parameters().unwrap_or(&[]) {
            let ResourceClause::Named { binding, .. } = parameter else {
                unreachable!()
            };
            if variables.contains_key(&binding.name) {
                return Err(ClickError::new(format!(
                    "contract proof parameter `{}` conflicts with a C parameter",
                    binding.name
                )));
            }
            // A named contract's proof parameter stands for an instance the
            // caller supplies, so its resource arguments name the signature's
            // own parameters. The null pointer constant is a position a
            // return-side clause can name, not one a caller can pass here.
            if let ResourceClause::Named { resource, .. } = parameter
                && let ResourceClause::Declared {
                    arguments,
                    parameter_types,
                    ..
                } = resource.as_ref()
                && arguments.iter().zip(parameter_types).any(|(argument, ty)| {
                    crate::surface::lowering::argument_is_null_pointer_constant(argument, *ty)
                })
            {
                return Err(ClickError::new(format!(
                    "contract proof parameter `{}` must name the signature's parameters",
                    binding.name
                )));
            }
            validate_resource_clause(
                parameter,
                resources,
                &recursive_resources,
                click_functions,
                &click_function_types,
                &variables,
                &format!("proof parameter in contract `{}`", definition.name()),
            )?;
        }
    }
    let function_blocks = file
        .contract_definitions()
        .iter()
        .map(ContractDefinition::function_block)
        .chain(library.function_blocks())
        .chain(file.function_blocks());
    fn internal_interfaces(source: &ClickFile) -> impl Iterator<Item = &FunctionBlock> {
        source
            .cpp_virtual_interfaces
            .values()
            .chain(source.binding_contracts.written.values())
            .chain(
                source
                    .override_contracts
                    .values()
                    .map(ContractDefinition::function_block),
            )
    }
    for (function, internal_interface) in function_blocks
        .map(|block| (block, false))
        .chain(internal_interfaces(file).map(|block| (block, true)))
    {
        crate::surface::enter_ambient_declaration(function.signature().name());
        if !internal_interface && !function_specs.insert(function.signature().name().to_string()) {
            return Err(ClickError::new(format!(
                "duplicate contract or C function spec `{}`",
                function.signature().name()
            )));
        }
        if user_click_functions.contains(function.signature().name()) {
            return Err(ClickError::new(format!(
                "`{}` is defined as both a Click function and a C function spec",
                function.signature().name()
            )));
        }
        if theorems.contains_key(function.signature().name()) {
            return Err(ClickError::new(format!(
                "`{}` is defined as both a theorem and a C function spec",
                function.signature().name()
            )));
        }
    }
    for function in local
        .contract_definitions()
        .iter()
        .map(ContractDefinition::function_block)
        .chain(library.function_blocks())
        .chain(local.function_blocks())
        .chain(internal_interfaces(local))
    {
        crate::surface::enter_ambient_declaration(function.signature().name());
        let requires_type_environment =
            function_signature_type_environment(function.signature(), false);
        let ensures_type_environment =
            function_signature_type_environment(function.signature(), true);
        validate_declaration_lambda_bindings(
            function.ensures(),
            &requires_type_environment,
            &BinderSet::new(),
            &click_function_types,
            &format!("declaration bindings in `{}`", function.signature().name()),
        )?;

        reject_duplicate_owned_declared_resource_clauses(
            function
                .requires()
                .iter()
                .filter_map(|requirement| match requirement {
                    Requirement::Resource(resource) => Some(resource),
                    _ => None,
                }),
            &format!("requires clauses in `{}`", function.signature().name()),
        )?;
        reject_duplicate_owned_declared_resource_clauses(
            function
                .ensures()
                .iter()
                .filter_map(|ensure| match ensure.ensure() {
                    Ensure::Resource(resource) => Some(resource),
                    _ => None,
                }),
            &format!("ensures clauses in `{}`", function.signature().name()),
        )?;

        for resource in function.constructs() {
            validate_resource_clause(
                resource,
                resources,
                &recursive_resources,
                click_functions,
                &click_function_types,
                &ensures_type_environment,
                &format!("constructs clause in `{}`", function.signature().name()),
            )?;
            let ResourceClause::Declared {
                access: ResourceAccessMode::Own,
                kind: ResourceKind::Token,
                name,
                ..
            } = resource
            else {
                return Err(ClickError::new(format!(
                    "`constructs` in `{}` requires an owned abstract resource token",
                    function.signature().name()
                )));
            };
            if resource_definition_map
                .get(name.as_str())
                .is_some_and(|definition| definition.composite_body().is_some())
            {
                return Err(ClickError::new(format!(
                    "`constructs` in `{}` requires an abstract resource token; `{name}` is composite",
                    function.signature().name()
                )));
            }
        }

        let mut view_variables = None;
        for view in &function.iterated_views {
            for term in [&view.lower, &view.upper] {
                let expression =
                    crate::surface::lowering::resource_argument_to_program_expression(term)?;
                if !matches!(
                    expression,
                    crate::kernel::ProgramExpression::Variable(_)
                        | crate::kernel::ProgramExpression::Value(_)
                ) || infer_program_expression_type(&expression, &requires_type_environment)
                    != Some(InterfaceType::Int32)
                {
                    return Err(ClickError::new(
                        "iterated view bounds must be int32 parameters or literals",
                    )
                    .with_kind(ClickErrorKind::Type));
                }
            }
            let variables = view_variables.get_or_insert_with(|| requires_type_environment.clone());
            if variables.contains_key(view.index.as_str()) || view.index == "result" {
                return Err(ClickError::new(format!(
                    "iterated view index `{}` shadows a parameter or result",
                    view.index
                ))
                .with_kind(ClickErrorKind::Type));
            }
            variables.insert(view.index.clone(), InterfaceType::Int32);
            validate_resource_clause(
                &view.element,
                resources,
                &recursive_resources,
                click_functions,
                &click_function_types,
                variables,
                "iterated view",
            )?;
            variables.remove(&view.index);
        }
        let validate_proposition =
            |proposition: &SyntaxProposition,
             clause: &str,
             variables: &BinderMap<InterfaceType>| {
                let context = format!("{clause} clause in `{}`", function.signature().name());
                validate_contract_proposition_names(
                    proposition,
                    variables,
                    &function.program_object_names,
                    clause,
                    &context,
                )?;
                refuse_a_local_outside_the_body(proposition, function, &context)?;
                if clause == "requires" && proposition_names_a_point_after_entry(proposition) {
                    return Err(ClickError::new(format!(
                        "`at(...)` past `function.entry`, and call results or parameters, name \
                         points of `{}`'s body, which a requirement precedes; they are not \
                         available in {context}",
                        function.signature().name()
                    )));
                }
                reject_held_outside_execution(proposition, &context)?;
                validate_predicate_calls_in_proposition(
                    proposition,
                    &proposition_calls,
                    click_functions,
                    &context,
                )?;
                validate_contract_applications_in_proposition(
                    proposition,
                    &contracts,
                    variables,
                    &click_function_types,
                    &context,
                )?;
                refuse_bool_literal_comparisons(
                    proposition,
                    variables,
                    &click_function_types,
                    &context,
                )?;
                validate_theorem_proposition_expression_types(
                    proposition,
                    variables,
                    &BinderSet::new(),
                    &click_function_types,
                    &context,
                )
                .map_err(|error| {
                    if function.is_external() && function.signature().has_abstract_types() {
                        let name = function.signature().name();
                        error
                            .with_context(
                                crate::surface::verification::generic_interface_abstract_type_context(
                                    name,
                                ),
                            )
                            .at_declaration(name)
                    } else {
                        error
                    }
                })
            };
        for requirement in function.requires() {
            if let Some(proposition) = requirement.proposition() {
                validate_proposition(proposition, "requires", &requires_type_environment)?;
            } else if let Requirement::Resource(resource) = requirement {
                validate_resource_clause(
                    resource,
                    resources,
                    &recursive_resources,
                    click_functions,
                    &click_function_types,
                    &requires_type_environment,
                    &format!("requires clause in `{}`", function.signature().name()),
                )?;
            }
        }

        for ensure in function.ensures() {
            match ensure.ensure() {
                Ensure::Proposition(proposition) => {
                    validate_proposition(proposition, "ensures", &ensures_type_environment)?;
                }
                Ensure::Resource(resource) => {
                    let context = format!("ensures clause in `{}`", function.signature().name());
                    validate_resource_clause(
                        resource,
                        resources,
                        &recursive_resources,
                        click_functions,
                        &click_function_types,
                        &ensures_type_environment,
                        &context,
                    )?
                }
            }
        }

        refuse_a_place_returned_twice(function)?;
        refuse_a_borrow_spelled_as_two_transfers(function)?;

        // Check the written declaration. A valid consuming contract may
        // specialize to no effects, for example consumes T(x) at T = u32.
        if !function.generated_instance
            && function.ensures().is_empty()
            && function.exceptional_ensures().is_empty()
            && function.dependent_transfers.is_empty()
            && !function
                .requires()
                .iter()
                .any(requirement_contains_resource)
        {
            return Err(ClickError::new(format!(
                "`{}` must contain at least one `ensures`, `exceptional ensures`, or resource-consuming `requires` clause",
                function.signature().name()
            )));
        }
    }

    crate::surface::clear_ambient_proof_source();
    Ok(())
}

/// Refuse unbound value names before a contract reaches proof lowering.
/// The shared collector removes lexical binders (quantifiers, lets, folds,
/// and match arms). Calls have their own declaration checks; qualified C
/// objects are resolved by the source-aware parser rather than this scope.
fn validate_contract_proposition_names(
    proposition: &SyntaxProposition,
    variables: &BinderMap<InterfaceType>,
    program_objects: &BTreeSet<String>,
    clause: &str,
    context: &str,
) -> Result<(), ClickError> {
    let mut names = BTreeSet::new();
    crate::surface::lowering::collect_click_proposition_referenced_names(proposition, &mut names);
    if let Some(name) = names.iter().find(|name| {
        !variables.contains_key(*name) && !program_objects.contains(*name) && !name.contains("::")
    }) {
        if name == "result" && clause == "ensures" {
            return Err(ClickError::new(format!(
                "`result` is not available in {context}"
            )));
        }
        return Err(ClickError::new(format!(
            "unknown name `{name}` in `{clause} {}` ({context})",
            describe_click_proposition(proposition),
        )));
    }
    Ok(())
}

/// A block-scope local exists only while the body runs: a clause reads it
/// at a point of the body, under `at(...)`, never bare at entry or exit.
fn refuse_a_local_outside_the_body(
    proposition: &SyntaxProposition,
    function: &FunctionBlock,
    context: &str,
) -> Result<(), ClickError> {
    if function.local_object_names.is_empty() {
        return Ok(());
    }
    let parameters = function
        .signature()
        .parameters()
        .iter()
        .map(|parameter| parameter.name())
        .collect::<BTreeSet<_>>();
    match crate::surface::proposition_current_names(proposition)
        .into_iter()
        .find(|name| {
            // A bare `result` is the contract's result, never a local
            // the body happens to name `result`.
            name != "result"
                && function.local_object_names.contains(name)
                && !parameters.contains(name.as_str())
        }) {
        Some(name) => Err(ClickError::new(format!(
            "`{name}` is a local of `{}`, which exists only while its body runs; \
             read it at a point of the body, as `at(statement(i).exit, {name})`, in {context}",
            function.signature().name()
        ))),
        None => Ok(()),
    }
}

/// A function cannot hand back two owners of one place. `owns X` already
/// returns `X`, so `owns X; produces X;` returns it twice, and so does
/// `produces X; produces X;`. The kernel refuses such an exit state, but only
/// while checking a proof and without naming the place, and a contract with
/// no body to check would be accepted and then be unusable at every call.
///
/// The check is by spelling, on unconditional clauses. An `owns` clause is
/// read at entry and a `produces` clause at exit, so the two name the same
/// place for certain only when the place does not depend on memory the
/// function may change. A place reached through a loaded pointer
/// (`owns p->data[0..n]; produces p->data[0..n];`) can be a different
/// allocation at exit, and is left to the proof.
fn refuse_a_place_returned_twice(function: &FunctionBlock) -> Result<(), ClickError> {
    let returned = function
        .ensures()
        .iter()
        .filter(|clause| clause.condition().is_none())
        .filter_map(|clause| {
            let Ensure::Resource(resource) = clause.ensure() else {
                return None;
            };
            let ResourceClause::OwnMemory(segment) = resource.without_name() else {
                return None;
            };
            Some((segment, clause.borrowed()))
        })
        .collect::<Vec<_>>();
    for (index, (left, left_borrowed)) in returned.iter().enumerate() {
        for (right, right_borrowed) in &returned[index + 1..] {
            // The whole clause, not its range alone: fields of different
            // widths share a range index and differ in their element.
            if left != right {
                continue;
            }
            let same_state = left_borrowed == right_borrowed;
            if *left_borrowed && *right_borrowed {
                // Two `owns` clauses collide at entry, where the entry
                // resources are checked.
                continue;
            }
            let fixed_place = [&left.base, &left.start, &left.end]
                .into_iter()
                .all(program_expression_reads_no_memory);
            if !same_state && !fixed_place {
                continue;
            }
            let place = crate::surface::diagnostics::describe_contract_segment(left);
            let how = if same_state {
                format!("produces `{place}` twice")
            } else {
                format!("both owns and produces `{place}`; `owns` already returns it")
            };
            return Err(ClickError::new(format!(
                "`{}` {how}, so it would return two owners of one place",
                function.signature().name()
            ))
            .with_kind(ClickErrorKind::Type));
        }
    }
    Ok(())
}

/// One spelling per form: `consumes X; produces X;` with the same `X` is the
/// borrow `owns X;`. Both hand `X` to the callee at entry and give it back at
/// exit, and both leave every value inside `X` to the contract's `ensures`.
///
/// The check is by spelling, on unconditional clauses, and only where the two
/// clauses certainly name one resource. A `consumes` clause is read at entry
/// and a `produces` clause at exit, so a place or argument that reads memory
/// (`consumes list(node->next); produces list(node->next);`) can name another
/// object at exit; that pair is a real transformation and stays. A pair whose
/// instances carry different names, or whose produced resource is guarded,
/// also stays. So does a pair of `uninitialized(...)` memory: `owns` promises
/// the caller that what it wrote there survives, and the pair does not.
fn refuse_a_borrow_spelled_as_two_transfers(function: &FunctionBlock) -> Result<(), ClickError> {
    let mut borrowed = function
        .ensures()
        .iter()
        .filter(|clause| clause.borrowed())
        .filter_map(|clause| match clause.ensure() {
            Ensure::Resource(resource) => Some(resource),
            Ensure::Proposition(_) => None,
        })
        .collect::<Vec<_>>();
    // An `owns` clause is a requirement paired with a borrowed return; every
    // other owned requirement is a `consumes` clause.
    let mut consumed = Vec::new();
    for requirement in function.requires() {
        let Requirement::Resource(resource) = requirement else {
            continue;
        };
        if let Some(index) = borrowed.iter().position(|held| *held == resource) {
            borrowed.swap_remove(index);
            continue;
        }
        consumed.push(resource);
    }
    for clause in function.ensures() {
        if clause.borrowed() || clause.condition().is_some() {
            continue;
        }
        let Ensure::Resource(produced) = clause.ensure() else {
            continue;
        };
        if !resource_names_one_place_at_entry_and_exit(produced)
            || resource_is_unwritten_memory(produced)
            || !consumed.contains(&produced)
        {
            continue;
        }
        let target = crate::surface::printing::format_resource_target(produced);
        let proof = if matches!(clause.proof(), SourceProof::Default) {
            String::new()
        } else {
            ", with the `produces` clause's proof".to_string()
        };
        return Err(ClickError::new(format!(
            "`{}` consumes and produces `{target}`; write the one clause `owns {target};`{proof}",
            function.signature().name()
        ))
        .with_kind(ClickErrorKind::Type));
    }
    Ok(())
}

/// Whether a resource clause names memory as `uninitialized(...)`.
fn resource_is_unwritten_memory(resource: &ResourceClause) -> bool {
    match resource.without_name() {
        ResourceClause::OwnMemory(segment) => segment.is_uninitialized(),
        ResourceClause::MemoryAggregate { segments, .. } => {
            segments.iter().any(ContractSegment::is_uninitialized)
        }
        _ => false,
    }
}

/// Whether an unconditional resource clause names the same resource read at
/// a function's entry and at its exit: its places and arguments are built from
/// parameters and constants alone.
fn resource_names_one_place_at_entry_and_exit(resource: &ResourceClause) -> bool {
    let fixed_segment = |segment: &ContractSegment| {
        [&segment.base, &segment.start, &segment.end]
            .into_iter()
            .all(program_expression_reads_no_memory)
    };
    let fixed_expression = |expression: &SyntaxTerm| {
        contract_expression_as_program_expression(expression)
            .is_some_and(|expression| program_expression_reads_no_memory(&expression))
    };
    match resource {
        ResourceClause::OwnMemory(segment) => fixed_segment(segment),
        ResourceClause::MemoryAggregate {
            access: ResourceAccessMode::Own,
            segments,
        } => segments.iter().all(fixed_segment),
        ResourceClause::Named { resource, .. } => {
            resource_names_one_place_at_entry_and_exit(resource)
        }
        ResourceClause::Quantified { quantity, resource } => {
            fixed_expression(quantity) && resource_names_one_place_at_entry_and_exit(resource)
        }
        ResourceClause::Declared {
            access: ResourceAccessMode::Own,
            arguments,
            resource_type_arguments,
            resource_arguments,
            ..
        } => {
            resource_type_arguments.is_empty()
                && resource_arguments.is_empty()
                && arguments.iter().all(fixed_expression)
        }
        _ => false,
    }
}

/// Whether an expression is built from parameters and constants alone, so
/// that it denotes the same value at a function's entry and exit.
pub(in crate::surface) fn program_expression_reads_no_memory(
    expression: &ProgramExpression,
) -> bool {
    match expression {
        ProgramExpression::Variable(_) | ProgramExpression::Value(_) => true,
        ProgramExpression::Add(left, right)
        | ProgramExpression::Subtract(left, right)
        | ProgramExpression::Multiply(left, right) => {
            program_expression_reads_no_memory(left) && program_expression_reads_no_memory(right)
        }
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => {
            program_expression_reads_no_memory(pointer)
        }
        ProgramExpression::Cast { expression, .. } => {
            program_expression_reads_no_memory(expression)
        }
        // `&q[i]` is an address computed from `q` and `i`; nothing is loaded.
        ProgramExpression::AddressOf(place) => match place.as_ref() {
            ProgramExpression::Index(base, index) => {
                program_expression_reads_no_memory(base)
                    && program_expression_reads_no_memory(index)
            }
            _ => false,
        },
        _ => false,
    }
}

fn validate_contract_applications_in_proposition(
    proposition: &SyntaxProposition,
    contracts: &BinderMap<(InterfaceType, &ContractDefinition)>,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    for leaf in super::proposition_leaves(proposition) {
        validate_contract_applications_in_proposition_one(
            leaf,
            contracts,
            variables,
            click_functions,
            context,
        )?;
    }
    Ok(())
}

fn validate_contract_applications_in_proposition_one(
    proposition: &SyntaxProposition,
    contracts: &BinderMap<(InterfaceType, &ContractDefinition)>,
    variables: &BinderMap<InterfaceType>,
    click_functions: &BinderMap<ClickFunctionType>,
    context: &str,
) -> Result<(), ClickError> {
    match proposition {
        SyntaxProposition::Value(_) => Ok(()),
        SyntaxProposition::PredicateCall { name, arguments } => {
            if validate_builtin_predicate(name, arguments, variables, click_functions, context)? {
                return Ok(());
            }
            let Some((expected, contract)) = contracts.get(name) else {
                return Ok(());
            };
            // The function value comes first; the rest are the contract's
            // value parameters, whose count the parser checked by name and
            // whose exact types the kernel checks where it binds them.
            let Some((argument, values)) = arguments.split_first() else {
                return Err(ClickError::new(format!(
                    "contract `{name}` expects one function-pointer argument in {context}"
                )));
            };
            let parameters = contract.function_block().signature().parameters();
            for (value, parameter) in values
                .iter()
                .zip(&parameters[contract.call_parameters().len()..])
            {
                if matches!(parameter.interface_type(), InterfaceType::Parameter(_)) {
                    continue;
                }
                let actual =
                    infer_contract_expression_type(value, variables, click_functions, context)?;
                if actual.is_some_and(|actual| actual.is_thin_pointer()) {
                    return Err(ClickError::new(format!(
                        "contract `{name}` value parameters are scalars, got {} in {context}",
                        actual
                            .map_or_else(|| "an unknown type".to_string(), describe_interface_type)
                    )));
                }
            }
            // A named C function's address carries its precise signature in
            // the built kernel environment rather than in the pure theorem's
            // local variable map. Accept the address shape here; contract
            // refinement later checks the exact lowered signature before it
            // can issue authority.
            let actual = match contract_expression_function_address(argument) {
                Some(_) => Some(*expected),
                None => {
                    infer_contract_expression_type(argument, variables, click_functions, context)?
                }
            };
            if actual != Some(*expected) {
                return Err(ClickError::new(format!(
                    "contract `{name}` expects {}, got {} in {context}",
                    describe_interface_type(*expected),
                    actual.map_or_else(|| "an unknown type".to_string(), describe_interface_type),
                )));
            }
            Ok(())
        }
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            validate_contract_applications_in_proposition(
                left,
                contracts,
                variables,
                click_functions,
                context,
            )?;
            validate_contract_applications_in_proposition(
                right,
                contracts,
                variables,
                click_functions,
                context,
            )
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::At {
            proposition: body, ..
        } => validate_contract_applications_in_proposition(
            body,
            contracts,
            variables,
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
            let mut variables = variables.clone();
            match interface_type {
                ClickType::Resource => {
                    variables.remove(name);
                }
                ClickType::Program(interface_type) => {
                    variables.insert(name.clone(), *interface_type);
                }
                ClickType::Integer => {
                    variables.remove(name);
                }
                ClickType::Algebraic(_) => {
                    variables.remove(name);
                }
                ClickType::Proposition | ClickType::Function { .. } | ClickType::Parameter(_) => {
                    return Err(ClickError::new(
                        "this quantifier binder type is not supported",
                    ));
                }
            }
            validate_contract_applications_in_proposition(
                body,
                contracts,
                &variables,
                click_functions,
                context,
            )
        }
        SyntaxProposition::RangeAll { item, body, .. }
        | SyntaxProposition::RangeAny { item, body, .. } => {
            let mut variables = variables.clone();
            variables.insert(item.clone(), InterfaceType::Int32);
            validate_contract_applications_in_proposition(
                body,
                contracts,
                &variables,
                click_functions,
                context,
            )
        }
        SyntaxProposition::Comparison { .. }
        | SyntaxProposition::FloatClassification { .. }
        | SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Loadable { .. }
        | SyntaxProposition::Defined { .. }
        | SyntaxProposition::IsA { .. } => Ok(()),
    }
}

/// The refusal for a resource `requires` clause in a pure theorem.
///
/// A theorem has no resource context, so `owns` and `consumes` have nothing to
/// take and nothing to give back. Readability is the one thing a range still
/// means without an owner, and `views` is how a theorem says it, so the
/// sentence names the clause the reader most likely wanted.
pub(in crate::surface) fn theorem_resource_clause_refusal(theorem_name: &str) -> String {
    format!(
        "pure theorem `{theorem_name}` cannot require a resource: applying a theorem lends, \
         consumes and separates nothing. A theorem states that a range is readable with `views \
         v[lo..hi];`, which its proof assumes and anyone who applies it owes"
    )
}

/// The refusal for a resource `ensures` clause in a pure theorem.
pub(in crate::surface) fn theorem_resource_conclusion_refusal(theorem_name: &str) -> String {
    format!(
        "pure theorem `{theorem_name}` cannot conclude a resource: applying a theorem creates and \
         returns nothing. A theorem states that a range is readable with `views v[lo..hi];` among \
         its requirements, and concludes propositions only"
    )
}

fn reject_held_outside_execution(
    proposition: &SyntaxProposition,
    context: &str,
) -> Result<(), ClickError> {
    let mut pending = vec![proposition];
    while let Some(current) = pending.pop() {
        match current {
            SyntaxProposition::PredicateCall { name, .. } if name == "held" => {
                return Err(ClickError::new(format!(
                    "`held` describes the current execution path and cannot appear in {context}"
                )));
            }
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            SyntaxProposition::Not(body)
            | SyntaxProposition::At {
                proposition: body, ..
            }
            | SyntaxProposition::ForAll { body, .. }
            | SyntaxProposition::Exists { body, .. }
            | SyntaxProposition::RangeAll { body, .. }
            | SyntaxProposition::RangeAny { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(())
}

fn validate_theorem_definition(
    theorem: &TheoremDefinition,
    predicates: &BTreeMap<String, usize>,
    contracts: &BinderMap<(InterfaceType, &ContractDefinition)>,
    click_functions: &BTreeMap<String, usize>,
    click_function_types: &BinderMap<ClickFunctionType>,
) -> Result<(), ClickError> {
    if theorem.ensures().is_empty() {
        return Err(ClickError::new(format!(
            "theorem `{}` must contain at least one `ensures` clause",
            theorem.name()
        )));
    }

    let variables = theorem_type_environment(theorem);
    let integer_bindings: BinderSet = theorem
        .parameters()
        .iter()
        .filter(|parameter| matches!(parameter.click_type(), ClickType::Integer))
        .map(|parameter| parameter.name().to_string())
        .collect();
    validate_declaration_lambda_bindings(
        theorem.ensures(),
        &variables,
        &integer_bindings,
        click_function_types,
        &format!("declaration bindings in theorem `{}`", theorem.name()),
    )?;
    let validate_clause = |proposition: &SyntaxProposition, clause: &str| {
        let context = format!("{clause} clause in theorem `{}`", theorem.name());
        reject_held_outside_execution(proposition, &context)?;
        validate_predicate_calls_in_proposition(
            proposition,
            predicates,
            click_functions,
            &context,
        )?;
        validate_contract_applications_in_proposition(
            proposition,
            contracts,
            &variables,
            click_function_types,
            &context,
        )?;
        validate_theorem_proposition_expression_types(
            proposition,
            &variables,
            &integer_bindings,
            click_function_types,
            &context,
        )
    };
    for requirement in theorem.requires() {
        let Some(proposition) = requirement.theorem_proposition() else {
            return Err(ClickError::new(theorem_resource_clause_refusal(
                theorem.name(),
            )));
        };
        validate_clause(&proposition, "requires")?;
    }

    for ensure in theorem.ensures() {
        let Ensure::Proposition(proposition) = ensure.ensure() else {
            return Err(ClickError::new(theorem_resource_conclusion_refusal(
                theorem.name(),
            )));
        };
        validate_clause(proposition, "ensures")?;
        if theorem.executes.is_none() {
            validate_pure_theorem_proof(theorem.name(), ensure.proof())?;
        }
    }

    Ok(())
}

fn validate_resource_definition<'a>(
    definition: &'a ResourceDefinition,
    resource_definitions: &BTreeMap<&'a str, &'a ResourceDefinition>,
    resources: &BTreeMap<String, usize>,
    recursive_resources: &BTreeSet<String>,
    predicates: &BTreeMap<String, usize>,
    contracts: &BinderMap<(InterfaceType, &ContractDefinition)>,
    click_functions: &BTreeMap<String, usize>,
    click_function_types: &BinderMap<ClickFunctionType>,
    predicate_definitions: &BTreeMap<&str, &PredicateDefinition>,
    click_function_definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<(), ClickError> {
    let Some(composite_body) = definition.composite_body() else {
        return Ok(());
    };
    if composite_body.matched.is_some() {
        for (_, _, arm) in resource_match_arm_scopes(
            definition,
            |name| {
                spec_definitions
                    .functions
                    .algebraic_type_definitions
                    .get(name)
            },
            |name| resource_definitions.get(name).copied(),
        )? {
            validate_resource_definition(
                &arm,
                resource_definitions,
                resources,
                recursive_resources,
                predicates,
                contracts,
                click_functions,
                click_function_types,
                predicate_definitions,
                click_function_definitions,
                spec_definitions,
            )?;
        }
        return Ok(());
    }
    if let Some(scope) =
        resource_unmatched_body_scope(definition, |name| resource_definitions.get(name).copied())?
    {
        return validate_resource_definition(
            &scope,
            resource_definitions,
            resources,
            recursive_resources,
            predicates,
            contracts,
            click_functions,
            click_function_types,
            predicate_definitions,
            click_function_definitions,
            spec_definitions,
        );
    }
    if let Some(view) = resource_body_fields_as_parameters(definition)? {
        return validate_resource_definition(
            &view,
            resource_definitions,
            resources,
            recursive_resources,
            predicates,
            contracts,
            click_functions,
            click_function_types,
            predicate_definitions,
            click_function_definitions,
            spec_definitions,
        );
    }
    let mut variables: BinderMap<InterfaceType> = definition
        .parameters()
        .iter()
        .map(|parameter| (parameter.name().to_string(), parameter.interface_type()))
        .collect();
    for witness in composite_body.witnesses() {
        if variables
            .insert(witness.name().to_string(), witness.interface_type())
            .is_some()
        {
            return Err(ClickError::new(format!(
                "resource `{}` witness `{}` shadows a parameter",
                definition.name(),
                witness.name()
            )));
        }
    }
    let validate_proposition = |proposition: &SyntaxProposition, context: &str| {
        if proposition_contains_old_expression(proposition) {
            return Err(ClickError::new(format!(
                "`old(...)` is not available inside {context}"
            )));
        }
        if proposition_contains_at_expression(proposition) {
            return Err(ClickError::new(format!(
                "`at(...)` is not available inside {context}"
            )));
        }
        validate_predicate_calls_in_proposition(proposition, predicates, click_functions, context)?;
        validate_contract_applications_in_proposition(
            proposition,
            contracts,
            &variables,
            click_function_types,
            context,
        )?;
        validate_proposition_expression_types(
            proposition,
            &variables,
            click_function_types,
            context,
        )
    };
    if let Some(condition) = composite_body.condition() {
        validate_proposition(
            condition,
            &format!("resource `{}` condition", definition.name()),
        )?;
        let mut reads = Vec::new();
        ResourceReadCollector::new(
            predicate_definitions,
            click_function_definitions,
            definition.name(),
        )
        .proposition(condition, &mut reads)?;
        if let Some(read) = reads.first() {
            return Err(ClickError::new(format!(
                "resource `{}` condition must be load-free; `{}` reads memory",
                definition.name(),
                read.expression
            )));
        }
        // The body owns nothing until its condition holds, so no authority
        // in it can hold a population read by the condition still.
        validate_resource_count_authority(definition, condition, "condition", &[])?;
    }
    reject_duplicate_owned_declared_resource_clauses(
        composite_body.contains(),
        &format!("composite resource `{}` body", definition.name()),
    )?;
    validate_iterated_resource_clauses(
        definition,
        composite_body,
        &variables,
        click_function_types,
        predicate_definitions,
        click_function_definitions,
        spec_definitions,
    )?;
    for resource in composite_body.contains() {
        validate_resource_clause(
            resource,
            resources,
            recursive_resources,
            click_functions,
            click_function_types,
            &variables,
            &format!("composite resource `{}` body", definition.name()),
        )?;
    }
    validate_resource_fact_memory_read_authority(
        definition,
        composite_body,
        composite_body.facts(),
        composite_body.contains(),
        resource_definitions,
        |fact| {
            let context = format!("resource `{}` fact", definition.name());
            reject_held_outside_execution(fact, &context)?;
            validate_proposition(fact, &context)?;
            validate_resource_count_authority(definition, fact, "fact", composite_body.contains())
        },
        predicate_definitions,
        click_function_definitions,
        spec_definitions,
    )
}

/// Every population count a resource body reads must belong to an authority
/// that the same body owns outright. `create` and `destroy` need that
/// authority, so the count cannot change while the resource is folded.
fn validate_resource_count_authority(
    definition: &ResourceDefinition,
    proposition: &SyntaxProposition,
    position: &str,
    contains: &[ResourceClause],
) -> Result<(), ClickError> {
    let is_body_name = |binder: &SurfaceBinder| {
        let parameters = definition.parameters().iter().map(|it| it.name());
        let witnesses = definition
            .composite_body()
            .into_iter()
            .flat_map(|body| body.witnesses().iter().map(|it| it.name()));
        parameters.chain(witnesses).any(|name| *binder == *name)
    };
    let mut counts = Vec::new();
    collect_resource_counts(proposition, &is_body_name, &mut counts);
    for (count, shadowed) in counts {
        let covered = !shadowed
            && contains.iter().any(|clause| {
                owned_authority_population(clause)
                    .is_some_and(|population| same_population(population, count))
            });
        if !covered {
            return Err(ClickError::new(format!(
                "resource `{}` {position} reads `count({})`, but its body does not own the authority for that population, so the count could change while the resource is folded",
                definition.name(),
                describe_resource_clause(count)
            )));
        }
    }
    Ok(())
}

/// The resource whose population an `owns authority(...)` clause governs.
fn owned_authority_population(clause: &ResourceClause) -> Option<&ResourceClause> {
    match clause {
        ResourceClause::Named { resource, .. } => owned_authority_population(resource),
        ResourceClause::Declared {
            access: ResourceAccessMode::Own,
            name,
            resource_type_arguments,
            ..
        } if name == "authority" => resource_type_arguments.first(),
        _ => None,
    }
}

/// A family's first argument names the population; the others select members.
fn same_population(left: &ResourceClause, right: &ResourceClause) -> bool {
    match (left, right) {
        (
            ResourceClause::Declared {
                name: left,
                arguments: left_arguments,
                ..
            },
            ResourceClause::Declared {
                name: right,
                arguments: right_arguments,
                ..
            },
        ) => left == right && left_arguments.first() == right_arguments.first(),
        _ => false,
    }
}

/// Checks every iterated guarded-ownership clause of one body: the kernel can
/// read its shape, the index shadows nothing, the guard reads only cells the
/// same body owns (so no one can change it while the resource is folded), and
/// the guard cells are not themselves elements.
fn validate_iterated_resource_clauses(
    definition: &ResourceDefinition,
    composite_body: &CompositeResourceBody,
    variables: &BinderMap<InterfaceType>,
    click_function_types: &BinderMap<ClickFunctionType>,
    predicate_definitions: &BTreeMap<&str, &PredicateDefinition>,
    click_function_definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<(), ClickError> {
    let clauses = composite_body
        .contains()
        .iter()
        .filter_map(|clause| match clause {
            ResourceClause::Iterated(clause) => Some(clause.as_ref()),
            _ => None,
        })
        .collect::<Vec<_>>();
    if clauses.len() > 1 {
        return Err(ClickError::new(format!(
            "resource `{}` declares {} iterated ownership clauses; a body may declare at most one",
            definition.name(),
            clauses.len()
        )));
    }
    for clause in clauses {
        let context = format!(
            "resource `{}` iterated ownership clause `{}`",
            definition.name(),
            crate::surface::lowering::describe_iterated_clause(clause)
        );
        let index = &clause.binder;
        if variables.contains_key(index)
            || composite_body
                .fields
                .iter()
                .any(|field| field.name() == index)
        {
            return Err(ClickError::new(format!(
                "{context}: the index `{index}` shadows a parameter, field, or witness of the resource; choose a fresh index name"
            )));
        }
        let shape = crate::surface::lowering::iterated_clause_shape(clause)
            .map_err(|message| ClickError::new(format!("{context}: {message}")))?;
        // The range counts indices: its bounds are integers.
        for bound in [&shape.lower, &shape.upper] {
            let bound = SyntaxTerm::ProgramExpression(bound.clone());
            if let Some(bound_type) =
                infer_contract_expression_type(&bound, variables, click_function_types, &context)?
                && (bound_type.to_kernel_type().is_thin_pointer() || type_is_float(bound_type))
            {
                return Err(ClickError::new(format!(
                    "{context}: the index range bound `{}` has type `{}`; `{index}` ranges over integers",
                    crate::surface::diagnostics::describe_contract_expression(&bound),
                    describe_interface_type(bound_type)
                ))
                .with_kind(crate::surface::ClickErrorKind::Type));
            }
        }
        let guard = shape.guard.as_ref().ok_or_else(|| {
            ClickError::new(format!(
                "{context}: an unguarded clause is the plain range `owns base[lo..hi]`"
            ))
        })?;
        if guard.base == shape.element_base {
            return Err(ClickError::new(format!(
                "{context}: the guard cells and the elements are the same array; a guard must read cells the elements do not include"
            )));
        }
        // A range the body owns outright may share the elements' base: the
        // body's facts say which of those elements the guard excludes, and
        // a fold consumes both from one context, where owned memory is a
        // partition, so no cell is ever held twice.
        let mut scoped = variables.clone();
        scoped.insert(index, InterfaceType::Int32);
        let clause_guard = clause
            .guard
            .as_ref()
            .expect("a guarded clause keeps its guard proposition");
        for proposition in [&clause.range, clause_guard] {
            validate_proposition_expression_types(
                proposition,
                &scoped,
                click_function_types,
                &context,
            )?;
            if proposition_contains_old_expression(proposition)
                || proposition_contains_at_expression(proposition)
            {
                return Err(ClickError::new(format!(
                    "{context}: `old(...)` and `at(...)` are not available in a resource body"
                )));
            }
        }
        if let SyntaxProposition::Comparison { left, right, .. } = clause_guard {
            for side in [left, right] {
                let Some(ty) =
                    infer_contract_expression_type(side, &scoped, click_function_types, &context)?
                else {
                    continue;
                };
                if ty != InterfaceType::Int32 {
                    return Err(ClickError::new(format!(
                        "{context}: the guard compares `int32` cells in this slice, but `{}` has type `{}`",
                        crate::surface::diagnostics::describe_contract_expression(side),
                        describe_interface_type(ty)
                    )));
                }
            }
        }
        // The guard is read against the cells the body itself owns: state it
        // as the bounded fact `forall k. range implies guard` and ask the
        // same read-authority check a body fact gets. A guard over a cell the
        // body does not own could change while the resource is folded.
        let guard_fact = SyntaxProposition::ForAll {
            click_type: ClickType::Program(InterfaceType::Int32),
            name: index.to_string().into(),
            written_name: None,
            body: Box::new(SyntaxProposition::Implies(
                Box::new(clause.range.clone()),
                Box::new(clause_guard.clone()),
            )),
        };
        let no_values = BTreeMap::new();
        let guard_fact = crate::surface::lowering::substitute_click_proposition_in(
            &guard_fact,
            &crate::surface::lowering::ContractSubstitutions::with_body_fields_as_program_names(
                &no_values,
            ),
        )
        .map_err(|message| ClickError::new(format!("{context}: {message}")))?;
        validate_resource_fact_memory_read_authority(
            definition,
            composite_body,
            std::slice::from_ref(&guard_fact),
            &[],
            &BTreeMap::new(),
            |_| Ok(()),
            predicate_definitions,
            click_function_definitions,
            spec_definitions,
        )
        .map_err(|error| {
            ClickError::new(format!(
                "{context}: the guard must read only cells the same body owns, so that it cannot change while the resource is folded\n{}",
                error.raw_summary()
            ))
        })?;
    }
    Ok(())
}

/// The body of a field-bearing resource as definition validation reads it:
/// each C-typed field becomes a parameter, and every use of that field in
/// the body's facts and guard is spelled as that parameter. The kernel binds
/// a field by name exactly so while it folds or unfolds an instance, which is
/// how a memory endpoint or child argument names it; a matched constructor
/// payload is validated the same way (`resource_match_arm_scopes`). `None`
/// when the body has no C-typed field. A field that shares a parameter's name
/// is refused when the field schema is checked, and is left alone here.
fn resource_body_fields_as_parameters(
    definition: &ResourceDefinition,
) -> Result<Option<ResourceDefinition>, ClickError> {
    let Some(body) = definition.composite_body() else {
        return Ok(None);
    };
    let (scalar, other): (Vec<_>, Vec<_>) = body.fields.iter().cloned().partition(|field| {
        matches!(field.click_type, ClickType::Program(_))
            && !definition
                .parameters()
                .iter()
                .any(|parameter| parameter.name() == field.name())
    });
    if scalar.is_empty() {
        return Ok(None);
    }
    let no_values = BTreeMap::new();
    let substitutions = ContractSubstitutions::with_body_fields_as_program_names(&no_values);
    let mut parameters = definition.parameters.clone();
    parameters.extend(scalar.iter().map(|field| FunctionParameter {
        name: field.name.clone(),
        click_type: field.click_type.clone(),
        constant: false,
        pointee_constant: false,
        reference: false,
    }));
    let mut view = body.clone();
    view.fields = other;
    view.contains = body
        .contains
        .iter()
        .map(|resource| {
            crate::surface::verification::substitute_resource_clause_for_summary_in(
                resource,
                &substitutions,
            )
        })
        .collect::<Result<_, _>>()
        .map_err(ClickError::new)?;
    view.condition = body
        .condition
        .as_ref()
        .map(|condition| substitute_click_proposition_in(condition, &substitutions))
        .transpose()
        .map_err(ClickError::new)?;
    view.facts = body
        .facts
        .iter()
        .map(|fact| substitute_click_proposition_in(fact, &substitutions))
        .collect::<Result<_, _>>()
        .map_err(ClickError::new)?;
    Ok(Some(ResourceDefinition {
        name: definition.name.clone(),
        resource_parameters: definition.resource_parameters.clone(),
        parameters,
        composite_body: Some(view),
        field_schema: definition.field_schema.clone(),
        authorized: definition.authorized,
        sealed: definition.sealed,
    }))
}

/// The indices a quantified fact's guard admits: `start <= k and k < end`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct QuantifiedIndexRange {
    start: GuardBound,
    end: GuardBound,
    index: QuantifiedIndexType,
}

/// One bound a guard states for its index.
#[derive(Clone, Debug, Eq, PartialEq)]
struct GuardBound {
    value: ProgramExpression,
    /// Whether the guard compares the values themselves, as
    /// `to_integer(k) < to_integer(n)` does, and not their conversions.
    exact: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum QuantifiedIndexType {
    Declared(crate::kernel::MachineIntegerType),
    /// `(start..end).all(...)`: `uint64` when a bound is, otherwise `int32`.
    OfRangeBounds,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResourceFactRead {
    base: ProgramExpression,
    index: ProgramExpression,
    /// The index as written, for diagnostics.
    written_index: String,
    expression: String,
    enclosing_range: Option<QuantifiedIndexRange>,
    /// The bytes a typed read reaches from its base, when it is one.
    extent: Option<crate::kernel::AccessExtent>,
    /// For one subscript of an array object read whole, the length of the
    /// dimension it selects from. `index` only has to stay inside it.
    dimension: Option<u32>,
    /// What reads: a fact, or a clause's bound, base, argument, quantity or
    /// condition.
    position: &'static str,
    /// The bounds `viewable(base[start..end])` claims, when this is that claim
    /// and not a read. The body must hold the whole range: memory it does not
    /// hold can be freed while the resource is folded.
    claimed_range: Option<(ProgramExpression, ProgramExpression)>,
    /// Whether a contract reads this before its function ends: under `old`,
    /// or `at` any point but `function.exit`.
    at_entry: bool,
    /// Whether this is the load of an array object. As the base of an element
    /// it gives the element's address and reads nothing itself.
    array_object: bool,
    /// The guard it is read under; see [`ContractReads::guards`].
    guard: usize,
    /// Whether a contract reads this at a place the entry state does not
    /// decide, so that no memory held at entry is known to cover it.
    unplaced: bool,
}

impl ResourceFactRead {
    /// A read of what `base` points to.
    fn unindexed(base: ProgramExpression) -> Self {
        let index = crate::kernel::program_expression::int32_literal(0);
        Self {
            base,
            written_index: describe_program_expression(&index),
            index,
            expression: String::new(),
            enclosing_range: None,
            extent: None,
            dimension: None,
            position: "fact",
            claimed_range: None,
            at_entry: false,
            array_object: false,
            guard: 0,
            unplaced: false,
        }
    }
}

/// Close the scope of `binders` around `reads`. Outside it a binder's name
/// means something else, so replace it with one no parameter, clause or
/// enclosing quantifier can spell: a read through a binder must not borrow the
/// authority of an outer value that has the same name.
fn leave_binders<'a>(
    reads: &mut [ResourceFactRead],
    binders: impl IntoIterator<Item = &'a SurfaceBinder>,
) {
    if reads.is_empty() {
        return;
    }
    for binder in binders {
        let outside = ProgramExpression::Variable(SurfaceBinder::fresh().kernel_name());
        replace_binder(reads, binder, &outside);
    }
}

/// Put `outside` for `binder` in `reads`.
fn replace_binder(
    reads: &mut [ResourceFactRead],
    binder: &SurfaceBinder,
    outside: &ProgramExpression,
) {
    fn replace(
        expression: &mut ProgramExpression,
        from: &crate::kernel::BindingName,
        to: &ProgramExpression,
    ) {
        if let ProgramExpression::Variable(name) = expression {
            if name == from {
                *expression = to.clone();
            }
            return;
        }
        crate::kernel::program_expression::for_each_child_mut(expression, |child| {
            replace(child, from, to)
        });
    }
    let from = binder.kernel_name();
    for read in reads {
        replace(&mut read.base, &from, outside);
        replace(&mut read.index, &from, outside);
        let bounds = read
            .enclosing_range
            .iter_mut()
            .map(|range| (&mut range.start.value, &mut range.end.value))
            .chain(
                read.claimed_range
                    .iter_mut()
                    .map(|(start, end)| (start, end)),
            );
        for (start, end) in bounds {
            replace(start, &from, outside);
            replace(end, &from, outside);
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResourceFactScalarAssumption {
    source: String,
    proposition: Proposition,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResourceFactReadAuthorityAnalysis {
    covered: bool,
    notes: Vec<String>,
}

fn validate_resource_fact_memory_read_authority(
    definition: &ResourceDefinition,
    composite_body: &CompositeResourceBody,
    facts: &[SyntaxProposition],
    clauses: &[ResourceClause],
    resource_definitions: &BTreeMap<&str, &ResourceDefinition>,
    validate: impl Fn(&SyntaxProposition) -> Result<(), ClickError>,
    predicate_definitions: &BTreeMap<&str, &PredicateDefinition>,
    click_function_definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<(), ClickError> {
    let abstract_objects = definition
        .parameters()
        .iter()
        .filter_map(|parameter| {
            let ProgramType::Pointer(target) = parameter.interface_type().to_kernel_type() else {
                return None;
            };
            let extent = crate::kernel::AccessExtent::of_type(target.get());
            matches!(extent, crate::kernel::AccessExtent::Object(_))
                .then(|| (parameter.binding_name(), extent))
        })
        .collect::<BTreeMap<crate::kernel::BindingName, _>>();
    // Keep type checking, read collection and authorization in source order.
    // An empty body needs no symbolic state.
    let checks = facts.iter().map(|fact| {
        validate(fact)?;
        #[cfg(test)]
        RESOURCE_FACT_CHECKS.with(|count| count.set(count.get() + 1));
        let mut reads = Vec::new();
        ResourceReadCollector::new(
            predicate_definitions,
            click_function_definitions,
            definition.name(),
        )
        .proposition(fact, &mut reads)?;
        Ok::<_, ClickError>((Some(fact), reads))
    });
    // A folded resource is identified by its arguments alone, so what it owns
    // may not depend on a cell another owner can change: a read in a clause's
    // bounds, index, arguments, quantity or condition needs the same authority
    // as a fact's. The body's facts hold whenever its clauses are read.
    let clause_reads = std::iter::once_with(|| {
        let mut reads = Vec::new();
        let mut collector = ResourceReadCollector::new(
            predicate_definitions,
            click_function_definitions,
            definition.name(),
        );
        for clause in clauses {
            collector.clause(clause, &mut reads)?;
        }
        // A clause's plain `*p` of a type parameter reads the whole object,
        // `sizeof(T)` bytes, which may be none.
        for read in &mut reads {
            if let ProgramExpression::Variable(name) = &read.base
                && read.extent.is_none()
                && let Some(extent) = abstract_objects.get(name)
            {
                read.extent = Some(*extent);
            }
        }
        Ok::<_, ClickError>((None, reads))
    })
    .filter(|item| !matches!(item, Ok((_, reads)) if reads.is_empty()));
    let mut checks = checks.chain(clause_reads);
    let Some((mut fact, mut reads)) = checks.next().transpose()? else {
        return Ok(());
    };
    let mut values = pure_theorem_parameter_values(definition.parameters());
    // Witnesses are validated as opaque symbolic pointers: they exist for
    // the body's own clauses exactly as parameters do.
    for (index, witness) in composite_body.witnesses().iter().enumerate() {
        values.insert(
            witness.name().to_string(),
            crate::kernel::ProgramValue::typed_pointer(
                crate::kernel::Address::symbolic(crate::kernel::Variable(4_100_000 + index as u64)),
                witness.interface_type().to_kernel_type(),
            ),
        );
    }
    use crate::languages::interface::ImportedParameter;
    let validation_parameters = definition
        .parameters()
        .iter()
        .map(|parameter| {
            ImportedParameter::new(parameter.interface_type(), parameter.name().to_owned())
        })
        .chain(composite_body.witnesses().iter().map(|witness| {
            ImportedParameter::new(witness.interface_type(), witness.name().to_owned())
        }))
        .collect::<Vec<_>>();
    let arguments = validation_parameters
        .iter()
        .map(|parameter| {
            ProgramExpression::value(
                values
                    .get(parameter.name())
                    .expect("resource parameter value should exist")
                    .clone(),
            )
        })
        .collect::<Vec<_>>();
    let substitutions = validation_parameters
        .iter()
        .map(|parameter| {
            (
                parameter.name().to_owned(),
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    parameter.binding_name().clone(),
                )),
            )
        })
        .collect();
    // A contained resource's formation domains are part of the assumed body
    // while checking its fact declarations. Actual fold/use still owes them.
    // Set up one root before lowering the body and use it for declared facts.
    // A clause that reads goes after those that read less, so that it may read
    // a cell the body owns in a later clause.
    let mut ordered = composite_body.clone();
    ordered.contains.sort_by_cached_key(|clause| {
        let mut reads = Vec::new();
        // `clause_reads` reports a clause the collector refuses.
        let _ = ResourceReadCollector::new(
            predicate_definitions,
            click_function_definitions,
            definition.name(),
        )
        .clause(clause, &mut reads);
        reads.len()
    });
    // A clause may read a cell that a resource the body owns holds in turn.
    if !clauses.is_empty() {
        let mut stated = HashSet::new();
        for proposition in facts.iter().chain(&composite_body.condition) {
            collect_conjuncts(proposition, &mut stated);
        }
        ordered.contains = with_nested_memory(ordered.contains, &stated, resource_definitions);
    }
    let root = crate::kernel::ExecutionState::new().with_memory(SymbolicMemory::new());
    let (materialized, formation) = crate::surface::proof::probe_open_obligations(|| {
        instantiate_composite_resource_body_resources(
            definition.name(),
            &ordered,
            &substitutions,
            ParameterBinding::new(&validation_parameters, &arguments),
            &root,
            &PureFactContext::new(),
        )
    });
    let (memory, _) = materialized
    .map_err(|message| {
        ClickError::new(format!(
            "resource `{}` could not materialize contained memory while validating facts: {message}",
            definition.name()
        ))
    })?;
    let state = root.with_materialized_memory_at_current_point(memory);
    let at = state.program_point();
    let array_refs = pure_theorem_array_refs(definition.parameters(), &values, &at);
    let mut scalar_assumptions = formation
        .recorded
        .into_iter()
        .map(|debt| ResourceFactScalarAssumption {
            source: format!("resource `{}` body formation", definition.name()),
            proposition: debt.proposition,
        })
        .collect::<Vec<_>>();
    let empty_memory = SymbolicMemory::new();
    let empty_at = crate::kernel::ProgramPoint::starting_at(&empty_memory);
    let empty_array_refs = pure_theorem_array_refs(definition.parameters(), &values, &empty_at);
    let parameters = StatementParameters::new(
        definition.parameters(),
        validation_parameters
            .iter()
            .map(|p| (p.name().to_owned(), ClickType::Program(p.interface_type())))
            .collect(),
    );
    let instantiate = |clause: &StatementClause, array_refs, point| {
        #[cfg(test)]
        RESOURCE_SCALAR_INSTANTIATIONS.set(RESOURCE_SCALAR_INSTANTIATIONS.get() + 1);
        let state = ExecutionState::at_point(point);
        // A scalar condition is available only when it can be evaluated
        // with the memory allowed at this point in the validation.
        let proposition = crate::surface::proof::lower_fixed_state_proposition_through_kernel_with(
            clause.source(),
            &PureFactContext::new(),
            ContractEnvironment::new(&values, array_refs),
            FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
            spec_definitions,
            crate::surface::proof::FixedStateLoweringOptions {
                elaborated: Some(parameters.elaborate(clause, spec_definitions)),
                ..Default::default()
            },
        )
        .ok()?;
        Some(ResourceFactScalarAssumption {
            source: describe_click_proposition(clause.source()),
            proposition,
        })
    };
    let extend = |context, added: &[ResourceFactScalarAssumption]| {
        added
            .iter()
            .fold(context, |context: PureFactContext, scalar| {
                context.assume_proposition(crate::kernel::clone_proposition_iteratively(
                    &scalar.proposition,
                ))
            })
    };
    let mut prior = extend(PureFactContext::new(), &scalar_assumptions);
    // Keep checked clauses pending until a read needs them. In a body
    // with no reads none of these scalar propositions need evaluation.
    let mut pending = Vec::new();
    loop {
        let current = pending.len();
        if let Some(fact) = fact {
            // Inspect predicate bodies in declaration order even when no
            // later read will need the scalar condition.
            collect_resource_scalar_clauses(
                fact,
                predicate_definitions,
                &mut Vec::new(),
                &mut pending,
                definition.name(),
            )?;
        }
        if !reads.is_empty() {
            // Only earlier, checked facts may use the materialized body.
            let start = scalar_assumptions.len();
            scalar_assumptions.extend(
                pending
                    .drain(..current)
                    .filter_map(|clause| instantiate(&clause, &array_refs, &at)),
            );
            prior = extend(prior, &scalar_assumptions[start..]);
            // A fact may supply its own scalar bounds, but cannot assume
            // any read from the memory it is seeking permission to use.
            let start = scalar_assumptions.len();
            scalar_assumptions.extend(
                pending
                    .iter()
                    .filter_map(|clause| instantiate(clause, &empty_array_refs, &empty_at)),
            );
            let assumptions = extend(prior.clone(), &scalar_assumptions[start..]);
            // A clause's read is usually of a cell another clause names
            // exactly, so try that clause before the others.
            let (contained, named_cells) = if fact.is_some() {
                (composite_body.contains(), BTreeMap::new())
            } else {
                (
                    ordered.contains(),
                    clauses_by_first_cell(ordered.contains()),
                )
            };
            for read in reads {
                let analyze = |contained| {
                    analyze_resource_fact_read_authority(
                        &read,
                        contained,
                        &assumptions,
                        ContractEnvironment::new(&values, &array_refs),
                        &at,
                        spec_definitions,
                    )
                };
                if named_cells
                    .get(&(&read.base, &read.index))
                    .is_some_and(|clause| analyze(std::slice::from_ref(*clause)).covered)
                {
                    continue;
                }
                let analysis = analyze(contained);
                if !analysis.covered {
                    return Err(ClickError::new(resource_fact_read_authority_error(
                        definition.name(),
                        &read,
                        &analysis,
                        &scalar_assumptions,
                    )));
                }
            }
            scalar_assumptions.truncate(start);
        }
        let Some((next_fact, next_reads)) = checks.next().transpose()? else {
            return Ok(());
        };
        (fact, reads) = (next_fact, next_reads);
    }
}

fn collect_resource_scalar_clauses(
    proposition: &SyntaxProposition,
    predicate_definitions: &BTreeMap<&str, &PredicateDefinition>,
    visited_predicates: &mut Vec<String>,
    clauses: &mut Vec<StatementClause>,
    resource_name: &str,
) -> Result<(), ClickError> {
    match proposition {
        SyntaxProposition::Value(_) => Ok(()),
        SyntaxProposition::Comparison { .. }
        | SyntaxProposition::FloatClassification { .. }
        | SyntaxProposition::Loadable { .. }
        | SyntaxProposition::Defined { .. }
        | SyntaxProposition::IsA { .. } => {
            clauses.push(StatementClause::new(proposition.clone()));
            Ok(())
        }
        SyntaxProposition::At { proposition, .. } => collect_resource_scalar_clauses(
            proposition,
            predicate_definitions,
            visited_predicates,
            clauses,
            resource_name,
        ),
        SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. } => Ok(()),
        SyntaxProposition::And(left, right) => {
            collect_resource_scalar_clauses(
                left,
                predicate_definitions,
                visited_predicates,
                clauses,
                resource_name,
            )?;
            collect_resource_scalar_clauses(
                right,
                predicate_definitions,
                visited_predicates,
                clauses,
                resource_name,
            )
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            let Some(definition) = predicate_definitions
                .get(name.as_str())
                .filter(|p| p.body().is_some())
            else {
                return Ok(());
            };
            if visited_predicates.contains(name) {
                return Err(ClickError::new(format!(
                    "resource `{resource_name}` fact cannot use recursive predicate `{name}`"
                )));
            }
            visited_predicates.push(name.clone());
            let body = instantiate_click_predicate_definition(definition, arguments).map_err(
                |message| {
                    ClickError::new(format!(
                        "resource `{resource_name}` fact could not inspect predicate `{name}`: {message}"
                    ))
                },
            )?;
            let result = collect_resource_scalar_clauses(
                &body,
                predicate_definitions,
                visited_predicates,
                clauses,
                resource_name,
            );
            visited_predicates.pop();
            result
        }
        SyntaxProposition::Or(_, _)
        | SyntaxProposition::Not(_)
        | SyntaxProposition::Implies(_, _)
        | SyntaxProposition::ForAll { .. }
        | SyntaxProposition::Exists { .. }
        | SyntaxProposition::RangeAll { .. }
        | SyntaxProposition::RangeAny { .. } => Ok(()),
    }
}

/// Memoized source-body effects, separate from instantiated caller arguments.
/// A read-free body need not be substituted or traversed again at each call.
#[derive(Default)]
struct ResourceFunctionReadEffects {
    #[cfg(test)]
    body_inspections: usize,
    active: Vec<String>,
    read_free: BTreeSet<String>,
    reads_memory: BTreeSet<String>,
}

/// The definitions a contract or resource body may name.
type DefinitionLookup<'a, D> = Box<dyn Fn(&str) -> Option<&'a D> + 'a>;

/// What is true wherever a guarded part of a contract counts: `holds` under
/// the guards of `outer`, in the state that part is read in.
struct ReadGuard {
    outer: usize,
    proposition: SyntaxProposition,
    holds: bool,
}

/// What collecting a function contract's reads needs besides a resource
/// body's. There `old` and `at` are available, and a claim that memory is
/// live says nothing of its value.
struct ContractReads<'a> {
    /// Whether a name is a scalar object of static storage, read by naming it.
    is_static_scalar: Box<dyn Fn(&crate::kernel::BindingName) -> bool + 'a>,
    /// Whether what is collected now is read after entry, as an `ensures`
    /// clause is outside `old`.
    later: bool,
    /// Every guard met, and the innermost one, both counted from one. Zero is
    /// no guard.
    guards: Vec<ReadGuard>,
    guard: usize,
    /// How many binders have been given a value.
    binders: u64,
    /// How many values were met that the state decides without a read of
    /// memory: a resource's field, a count, what the function returns.
    decided_by_state: usize,
}

/// A place in what a collector has gone through.
#[derive(Clone, Copy)]
struct Collected {
    reads: usize,
    decided_by_state: usize,
}

struct ResourceReadCollector<'a> {
    predicate: DefinitionLookup<'a, PredicateDefinition>,
    click_function: DefinitionLookup<'a, ClickFunctionDefinition>,
    resource_name: &'a str,
    visited_predicates: Vec<String>,
    visited_functions: ResourceFunctionReadEffects,
    contract: Option<ContractReads<'a>>,
}

impl<'a> ResourceReadCollector<'a> {
    fn new(
        predicate_definitions: &'a BTreeMap<&'a str, &'a PredicateDefinition>,
        click_function_definitions: &'a BTreeMap<&'a str, &'a ClickFunctionDefinition>,
        resource_name: &'a str,
    ) -> Self {
        Self {
            predicate: Box::new(|name| predicate_definitions.get(name).copied()),
            click_function: Box::new(|name| click_function_definitions.get(name).copied()),
            resource_name,
            visited_predicates: Vec::new(),
            visited_functions: ResourceFunctionReadEffects::default(),
            contract: None,
        }
    }

    /// The reads of one of `function`'s contract clauses.
    fn for_contract(
        definitions: SpecDefinitions<'a>,
        function: &'a str,
        is_static_scalar: Box<dyn Fn(&crate::kernel::BindingName) -> bool + 'a>,
    ) -> Self {
        Self {
            predicate: Box::new(move |name| definitions.predicates.get(name)),
            click_function: Box::new(move |name| definitions.functions.get(name)),
            resource_name: function,
            visited_predicates: Vec::new(),
            visited_functions: ResourceFunctionReadEffects::default(),
            contract: Some(ContractReads {
                is_static_scalar,
                later: false,
                guards: Vec::new(),
                guard: 0,
                binders: 0,
                decided_by_state: 0,
            }),
        }
    }

    /// Collect `body` where every one of `guards` holds, or fails for `false`.
    /// A guard counts only with the value it has at entry (`as_at_entry`):
    /// what it says after that is no bound on what is read then.
    fn guarded(&mut self, proposition: &SyntaxProposition, holds: bool, as_at_entry: bool) {
        let Some(contract) = &mut self.contract else {
            return;
        };
        if !as_at_entry {
            return;
        }
        contract.guards.push(ReadGuard {
            outer: contract.guard,
            proposition: proposition.clone(),
            holds,
        });
        contract.guard = contract.guards.len();
    }

    fn collected(&self, reads: &[ResourceFactRead]) -> Collected {
        Collected {
            reads: reads.len(),
            decided_by_state: self.contract.as_ref().map_or(0, |it| it.decided_by_state),
        }
    }

    /// Whether everything collected since `first` has its value at entry.
    fn as_at_entry(&self, first: Collected, reads: &[ResourceFactRead]) -> bool {
        self.contract.as_ref().is_none_or(|contract| {
            !contract.later
                || contract.decided_by_state == first.decided_by_state
                    && reads[first.reads..]
                        .iter()
                        .all(|read| read.at_entry && !read.unplaced)
        })
    }

    /// Record a value the state decides without a read of memory.
    fn decided_by_state(&mut self) {
        if let Some(contract) = &mut self.contract {
            contract.decided_by_state += 1;
        }
    }

    /// Whether what is collected next is read after entry.
    fn set_later(&mut self, later: bool) {
        if let Some(contract) = &mut self.contract {
            contract.later = later;
        }
    }

    fn into_guards(self) -> Vec<ReadGuard> {
        self.contract
            .map_or_else(Vec::new, |contract| contract.guards)
    }

    fn guard(&self) -> usize {
        self.contract.as_ref().map_or(0, |contract| contract.guard)
    }

    fn restore_guard(&mut self, guard: usize) {
        if let Some(contract) = &mut self.contract {
            contract.guard = guard;
        }
    }

    /// Collect the parts of a chain of `and`, or of `or`, each where the parts
    /// before it hold, or fail: elsewhere it does not matter what it reads.
    /// The guards stay for what the chain itself guards.
    fn chain(
        &mut self,
        proposition: &SyntaxProposition,
        holds: bool,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        let mut parts = vec![proposition];
        while let Some(part) = parts.pop() {
            match part {
                SyntaxProposition::And(left, right) if holds => parts.extend([&**right, &**left]),
                SyntaxProposition::Or(left, right) if !holds => parts.extend([&**right, &**left]),
                part => {
                    let first = self.collected(reads);
                    self.proposition(part, reads)?;
                    self.guarded(part, holds, self.as_at_entry(first, reads));
                }
            }
        }
        Ok(())
    }

    /// Close the scope of `binders` around the reads and guards collected
    /// since there were `first_read` and `first_guard` of them.
    fn leave<'b>(
        &mut self,
        binders: impl IntoIterator<Item = (&'b SurfaceBinder, Option<&'b ClickType>)>,
        first_read: usize,
        first_guard: usize,
        reads: &mut [ResourceFactRead],
    ) {
        let Some(contract) = &mut self.contract else {
            leave_binders(
                &mut reads[first_read..],
                binders.into_iter().map(|(name, _)| name),
            );
            return;
        };
        if reads.len() == first_read {
            return;
        }
        for (binder, click_type) in binders {
            // A value of the binder's type, where one can be written: the
            // guards bound it, and the read's address is computed from it.
            let value = match click_type
                .and_then(ClickType::interface_type)
                .map(InterfaceType::to_kernel_type)
                .filter(|ty| crate::kernel::MachineIntegerType::from_program_type(*ty).is_some())
            {
                Some(ty) => {
                    contract.binders += 1;
                    let variable = crate::kernel::Variable::produced(
                        crate::kernel::Producer::EntryReadBinder,
                        contract.binders,
                    );
                    ProgramExpression::value(crate::kernel::symbolic_call_result(ty, variable))
                }
                None => ProgramExpression::Variable(SurfaceBinder::fresh().kernel_name()),
            };
            replace_binder(&mut reads[first_read..], binder, &value);
            let substitutions =
                BTreeMap::from([(binder.kernel_name(), SyntaxTerm::ProgramExpression(value))]);
            for guard in &mut contract.guards[first_guard..] {
                if let Ok(proposition) = crate::surface::lowering::substitute_click_proposition(
                    &guard.proposition,
                    &substitutions,
                ) {
                    guard.proposition = proposition;
                } else {
                    // Nothing is known where a guard cannot be stated.
                    guard.proposition = SyntaxProposition::Value(SyntaxTerm::ResourceWildcard);
                }
            }
        }
    }

    fn guards(&self) -> usize {
        self.contract
            .as_ref()
            .map_or(0, |contract| contract.guards.len())
    }

    /// The reads evaluating `lowered` makes, the whole of what `written`
    /// spells.
    fn program_reads(
        &mut self,
        written: &SyntaxTerm,
        lowered: &ProgramExpression,
        reads: &mut Vec<ResourceFactRead>,
    ) {
        let first = reads.len();
        collect_resource_fact_reads_from_program_expression(lowered, reads);
        if self.contract.is_none() {
            return;
        }
        if direct_memory_read(lowered).is_some()
            && let Some(read) = reads.last_mut()
        {
            read.expression = describe_contract_expression(written);
        }
        self.finish_program_reads(first, lowered, false, reads);
    }

    /// The reads evaluating `expression` makes, wherever it was written.
    fn bare_reads(&mut self, expression: &ProgramExpression, reads: &mut Vec<ResourceFactRead>) {
        let first = reads.len();
        collect_resource_fact_reads_from_program_expression(expression, reads);
        self.finish_program_reads(first, expression, false, reads);
    }

    /// Under the current guard, and with the static scalars `expression`
    /// reads by naming them. `place` is whether only its address is taken.
    fn finish_program_reads(
        &mut self,
        first: usize,
        expression: &ProgramExpression,
        place: bool,
        reads: &mut Vec<ResourceFactRead>,
    ) {
        let Some(contract) = &mut self.contract else {
            return;
        };
        let mut decided_by_state = 0;
        let mut pending = vec![(expression, place)];
        while let Some((expression, place)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let ProgramExpression::Variable(name) = expression {
                if *name == crate::kernel::CONTRACT_RESULT || name.named() == Some("result") {
                    decided_by_state += 1;
                }
                if !place && (contract.is_static_scalar)(name) {
                    let base = ProgramExpression::AddressOf(Box::new(expression.clone()));
                    reads.push(ResourceFactRead {
                        expression: describe_program_expression(expression),
                        ..ResourceFactRead::unindexed(base)
                    });
                }
                continue;
            }
            let place = matches!(
                expression,
                ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(..)
            );
            crate::kernel::program_expression::for_each_child(expression, |child| {
                pending.push((child, place));
            });
        }
        for read in &mut reads[first..] {
            read.guard = contract.guard;
        }
        contract.decided_by_state += decided_by_state;
    }

    /// A read whose place no C expression names, so that no clause covers it.
    fn unmatched(access: &SyntaxTerm, at_entry: bool, reads: &mut Vec<ResourceFactRead>) {
        let base = ProgramExpression::Variable(SurfaceBinder::fresh().kernel_name());
        reads.push(ResourceFactRead {
            expression: describe_contract_expression(access),
            at_entry,
            unplaced: true,
            ..ResourceFactRead::unindexed(base)
        });
    }

    /// `base` with the state its head names removed, and whether it named one:
    /// `old(a)[i]` reads `a[i]` in the old state.
    fn without_recorded_state(base: &SyntaxTerm) -> (&SyntaxTerm, bool) {
        let mut base = base;
        let mut recorded = false;
        while let SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } = base
        {
            base = inner;
            recorded = true;
        }
        (base, recorded)
    }

    /// Collect what is read at the point `selector` names, or at entry.
    fn recorded(
        &mut self,
        selector: Option<&ProgramPointSelector>,
        reads: &mut Vec<ResourceFactRead>,
        read: impl FnOnce(&mut Self, &mut Vec<ResourceFactRead>) -> Result<(), ClickError>,
    ) -> Result<(), ClickError> {
        let at_entry = selector.is_none_or(|ProgramPointSelector::ProgramPoint(point)| {
            point.region == CodeRegionRef::Function && point.kind == ProgramPointKind::Entry
        });
        let later = self
            .contract
            .as_mut()
            .map(|contract| std::mem::replace(&mut contract.later, !at_entry));
        let first = reads.len();
        let before = self.collected(reads);
        read(self, reads)?;
        if let (Some(contract), Some(later)) = (&mut self.contract, later) {
            contract.later = later;
            if at_entry {
                contract.decided_by_state = before.decided_by_state;
            }
        }
        if !crate::surface::program_point_can_name_result(selector) {
            for read in &mut reads[first..] {
                // The function may have moved what the place is computed from
                // since entry, so nothing held then is known to cover it.
                read.unplaced |= !at_entry && !read.at_entry;
                read.at_entry = true;
            }
        }
        Ok(())
    }

    fn proposition(
        &mut self,
        proposition: &SyntaxProposition,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        let resource_name = self.resource_name;
        // What is live, owned or typed changes with no read of memory.
        if matches!(
            proposition,
            SyntaxProposition::Separate { .. }
                | SyntaxProposition::Contains { .. }
                | SyntaxProposition::ResourceViewable { .. }
                | SyntaxProposition::Loadable { .. }
                | SyntaxProposition::Defined { .. }
                | SyntaxProposition::IsA { .. }
        ) {
            self.decided_by_state();
        }
        match proposition {
            SyntaxProposition::Value(expression) => self.expression(expression, reads),

            SyntaxProposition::Comparison { left, right, .. } => {
                self.expression(left, reads)?;
                self.expression(right, reads)
            }
            SyntaxProposition::FloatClassification { expression, .. } => {
                self.expression(expression, reads)
            }
            SyntaxProposition::Separate { left, right } => {
                self.subject(left, reads)?;
                self.subject(right, reads)
            }
            SyntaxProposition::ResourceViewable { resource } => {
                self.subject(resource, reads)?;
                self.viewable_claim(resource, reads)
            }
            SyntaxProposition::Contains { parent, child } => {
                self.subject(parent, reads)?;
                self.subject(child, reads)
            }
            SyntaxProposition::Loadable { segment } => {
                collect_resource_fact_reads_from_contract_segment(segment, reads);
                self.range_claim(segment, reads)
            }
            SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => self.expression(expression, reads),
            SyntaxProposition::At {
                selector,
                proposition,
            } => self.recorded(Some(selector), reads, |collector, reads| {
                collector.proposition(proposition, reads)
            }),
            SyntaxProposition::And(..) | SyntaxProposition::Or(..) => {
                let guard = self.guard();
                let holds = matches!(proposition, SyntaxProposition::And(..));
                self.chain(proposition, holds, reads)?;
                self.restore_guard(guard);
                Ok(())
            }
            SyntaxProposition::Implies(left, right) => {
                let guard = self.guard();
                self.chain(left, true, reads)?;
                self.proposition(right, reads)?;
                self.restore_guard(guard);
                Ok(())
            }
            SyntaxProposition::Not(body) => self.proposition(body, reads),
            SyntaxProposition::Exists {
                click_type,
                name,
                body,
                ..
            } => {
                let (first_body_read, first_guard) = (reads.len(), self.guards());
                self.proposition(body, reads)?;
                self.leave(
                    [(name, Some(click_type))],
                    first_body_read,
                    first_guard,
                    reads,
                );
                Ok(())
            }
            SyntaxProposition::ForAll {
                click_type,
                name,
                body,
                ..
            } => {
                let (first_body_read, first_guard) = (reads.len(), self.guards());
                if let SyntaxProposition::Implies(antecedent, consequent) = body.as_ref() {
                    let (guard, first) = (self.guard(), self.collected(reads));
                    self.chain(antecedent, true, reads)?;
                    let bounded_at_entry = self.as_at_entry(first, reads);
                    let first_consequent_read = reads.len();
                    self.proposition(consequent, reads)?;
                    self.restore_guard(guard);
                    if bounded_at_entry
                        && let Some(range) = quantified_index_interval(body, name, click_type)
                    {
                        for read in &mut reads[first_consequent_read..] {
                            if read.index == ProgramExpression::Variable((name.clone()).into()) {
                                read.enclosing_range = Some(range.clone());
                            }
                        }
                    }
                } else {
                    self.proposition(body, reads)?;
                }
                self.leave(
                    [(name, Some(click_type))],
                    first_body_read,
                    first_guard,
                    reads,
                );
                Ok(())
            }
            SyntaxProposition::RangeAll {
                start,
                end,
                item,
                body,
                ..
            } => self.over_range(start, end, item, reads, |collector, reads| {
                collector.proposition(body, reads)
            }),
            SyntaxProposition::RangeAny {
                start,
                end,
                item,
                body,
                ..
            } if self.contract.is_some() => {
                self.over_range(start, end, item, reads, |collector, reads| {
                    collector.proposition(body, reads)
                })
            }
            SyntaxProposition::RangeAny {
                start,
                end,
                item,
                body,
                ..
            } => {
                self.expression(start, reads)?;
                self.expression(end, reads)?;
                let (first_body_read, first_guard) = (reads.len(), self.guards());
                self.proposition(body, reads)?;
                self.leave([(item, None)], first_body_read, first_guard, reads);
                Ok(())
            }
            SyntaxProposition::PredicateCall { name, arguments } => {
                for argument in arguments {
                    self.expression(argument, reads)?;
                }
                let Some(definition) = (self.predicate)(name).filter(|p| p.body().is_some()) else {
                    return Ok(());
                };
                if self.visited_predicates.contains(name) {
                    if self.contract.is_some() {
                        let call = SyntaxTerm::Proposition(Box::new(proposition.clone()));
                        let at_entry = arguments.iter().any(contains_state_selector);
                        Self::unmatched(&call, at_entry, reads);
                        return Ok(());
                    }
                    return Err(ClickError::new(format!(
                        "resource `{resource_name}` fact cannot use recursive predicate `{name}`"
                    )));
                }
                self.visited_predicates.push(name.clone());
                let body = instantiate_click_predicate_definition(definition, arguments).map_err(
                |message| {
                    ClickError::new(format!(
                        "resource `{resource_name}` fact could not inspect predicate `{name}`: {message}"
                    ))
                },
            )?;
                let result = self.proposition(&body, reads);
                self.visited_predicates.pop();
                result
            }
        }
    }

    /// Collect `body`, which reads with `item` going over `start..end`.
    fn over_range(
        &mut self,
        start: &SyntaxTerm,
        end: &SyntaxTerm,
        item: &SurfaceBinder,
        reads: &mut Vec<ResourceFactRead>,
        body: impl FnOnce(&mut Self, &mut Vec<ResourceFactRead>) -> Result<(), ClickError>,
    ) -> Result<(), ClickError> {
        let first = self.collected(reads);
        self.expression(start, reads)?;
        self.expression(end, reads)?;
        let bounded_at_entry = self.as_at_entry(first, reads);
        let (first_body_read, first_guard) = (reads.len(), self.guards());
        body(self, reads)?;
        let bounds = [(start, "start"), (end, "end")].map(|(bound, side)| {
            contract_expression_as_program_expression(bound)
                .map(|value| GuardBound {
                    value,
                    exact: false,
                })
                .ok_or(side)
        });
        let range = match (bounds, &self.contract) {
            // Any other bound says nothing of what is read at entry.
            _ if !bounded_at_entry => None,
            ([Ok(start), Ok(end)], _) => Some(QuantifiedIndexRange {
                start,
                end,
                index: QuantifiedIndexType::OfRangeBounds,
            }),
            (_, Some(_)) => None,
            ([Err(side), _] | [_, Err(side)], None) => {
                return Err(ClickError::new(format!(
                    "resource `{}` range fact has a non-C {side}",
                    self.resource_name
                )));
            }
        };
        let ranged = reads[first_body_read..]
            .iter()
            .map(|read| read.index == ProgramExpression::Variable(item.clone().into()))
            .collect::<Vec<_>>();
        // The range's own bounds are outside the binder's scope, so close the
        // scope before recording them.
        self.leave([(item, None)], first_body_read, first_guard, reads);
        for (read, in_range) in reads[first_body_read..].iter_mut().zip(ranged) {
            if in_range {
                read.enclosing_range.clone_from(&range);
            }
        }
        Ok(())
    }

    /// The ranges `viewable(resource)` claims are live.
    fn viewable_claim(
        &self,
        resource: &ResourceSubject,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        if self.contract.is_some() {
            return Ok(());
        }
        match resource {
            ResourceSubject::Emp => Ok(()),
            ResourceSubject::Star(left, right) => {
                self.viewable_claim(left, reads)?;
                self.viewable_claim(right, reads)
            }
            ResourceSubject::Memory(segment) => self.range_claim(segment, reads),
            _ => Err(ClickError::new(format!(
                "resource `{}` fact can claim `viewable(...)` only of a memory range",
                self.resource_name
            ))),
        }
    }

    fn range_claim(
        &self,
        segment: &ContractSegment,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        if self.contract.is_some() {
            return Ok(());
        }
        if segment.state != ContractSegmentState::Current {
            return Err(ClickError::new(format!(
                "resource `{}` fact can claim `viewable(...)` only of memory in the current state",
                self.resource_name
            )));
        }
        let [base, start, end] =
            [&segment.base, &segment.start, &segment.end].map(describe_program_expression);
        reads.push(ResourceFactRead {
            base: segment.base.clone(),
            written_index: format!("{start}..{end}"),
            index: segment.start.clone(),
            expression: format!("viewable({base}[{start}..{end}])"),
            enclosing_range: None,
            extent: None,
            dimension: None,
            position: "fact",
            claimed_range: Some((segment.start.clone(), segment.end.clone())),
            at_entry: false,
            array_object: false,
            guard: 0,
            unplaced: false,
        });
        Ok(())
    }

    /// `part` of the read `access` as a C expression, the form in which reads
    /// are compared with the body's memory.
    fn matchable(
        &self,
        part: &SyntaxTerm,
        access: &SyntaxTerm,
    ) -> Result<ProgramExpression, ClickError> {
        contract_expression_as_program_expression(part).ok_or_else(|| {
            ClickError::new(format!(
                "resource `{}` fact reads `{}` in a form that cannot be matched to a contained memory resource with current read authority",
                self.resource_name,
                describe_contract_expression(access)
            ))
        })
    }

    fn clause(
        &mut self,
        clause: &ResourceClause,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        fn placed(reads: &mut [ResourceFactRead], first: usize, position: &'static str) {
            for read in &mut reads[first..] {
                read.position = position;
            }
        }
        fn segment(
            collector: &mut ResourceReadCollector<'_>,
            segment: &ContractSegment,
            reads: &mut Vec<ResourceFactRead>,
        ) {
            let first = reads.len();
            collect_clause_base_reads(&segment.base, reads);
            collector.finish_program_reads(first, &segment.base, false, reads);
            placed(reads, first, "base");
            let bounds = reads.len();
            for bound in [&segment.start, &segment.end] {
                collector.bare_reads(bound, reads);
            }
            placed(reads, bounds, "bound");
            if segment.state == ContractSegmentState::Old {
                for read in &mut reads[first..] {
                    read.at_entry = true;
                }
            }
        }
        match clause {
            ResourceClause::Conditional {
                condition,
                resource,
            } => {
                let first = reads.len();
                self.proposition(condition, reads)?;
                placed(reads, first, "condition");
                self.clause(resource, reads)
            }
            ResourceClause::Named { resource, .. } => self.clause(resource, reads),
            ResourceClause::ViewMemory(memory) | ResourceClause::OwnMemory(memory) => {
                segment(self, memory, reads);
                Ok(())
            }
            ResourceClause::MemoryAggregate { segments, .. } => {
                for memory in segments {
                    segment(self, memory, reads);
                }
                Ok(())
            }
            ResourceClause::Quantified { quantity, resource } => {
                let first = reads.len();
                self.expression(quantity, reads)?;
                placed(reads, first, "quantity");
                self.clause(resource, reads)
            }
            ResourceClause::Declared {
                arguments,
                resource_type_arguments,
                ..
            } => {
                let first = reads.len();
                for argument in arguments {
                    if !matches!(argument, SyntaxTerm::ResourceWildcard) {
                        self.expression(argument, reads)?;
                    }
                }
                placed(reads, first, "argument");
                for resource in resource_type_arguments {
                    self.clause(resource, reads)?;
                }
                Ok(())
            }
            // The range and guard are checked with the index bound, by
            // `validate_iterated_resource_clauses`.
            ResourceClause::Iterated(clause) => {
                let (first, first_guard) = (reads.len(), self.guards());
                segment(self, &clause.element, reads);
                self.leave([(&clause.binder, None)], first, first_guard, reads);
                Ok(())
            }
        }
    }

    fn subject(
        &mut self,
        resource: &ResourceSubject,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        if self.contract.is_some()
            && let ResourceSubject::At { selector, resource } = resource
        {
            return self.recorded(Some(selector), reads, |collector, reads| {
                collector.subject(resource, reads)
            });
        }
        if self.contract.is_some()
            && let ResourceSubject::Star(left, right) = resource
        {
            self.subject(left, reads)?;
            return self.subject(right, reads);
        }
        try_for_each_resource_input(resource, &mut |input| match input {
            ResourceInput::Expression(argument) => self.expression(argument, reads),
            ResourceInput::Segment(segment) if self.contract.is_some() => {
                let first = reads.len();
                collect_clause_base_reads(&segment.base, reads);
                self.finish_program_reads(first, &segment.base, false, reads);
                for bound in [&segment.start, &segment.end] {
                    self.bare_reads(bound, reads);
                }
                if segment.state == ContractSegmentState::Old {
                    reads[first..]
                        .iter_mut()
                        .for_each(|read| read.at_entry = true);
                }
                Ok(())
            }
            ResourceInput::Segment(segment) => {
                collect_resource_fact_reads_from_contract_segment(segment, reads);
                Ok(())
            }
        })
    }

    fn expression(
        &mut self,
        expression: &SyntaxTerm,
        reads: &mut Vec<ResourceFactRead>,
    ) -> Result<(), ClickError> {
        let resource_name = self.resource_name;
        match expression {
            SyntaxTerm::Package { operand: value, .. }
            | SyntaxTerm::MachineContext(_, value)
            | SyntaxTerm::IntegerContext(value) => self.expression(value, reads),

            SyntaxTerm::Proposition(proposition) => self.proposition(proposition, reads),
            SyntaxTerm::Resource(_)
            | SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionAllocation(_)
            | SyntaxTerm::RegionParameter { .. }
            | SyntaxTerm::RegionResource { .. }
            | SyntaxTerm::ResourceField(_) => {
                self.decided_by_state();
                Ok(())
            }
            SyntaxTerm::Lambda {
                parameters, body, ..
            } => {
                let (first_body_read, first_guard) = (reads.len(), self.guards());
                self.expression(body, reads)?;
                self.leave(
                    parameters.iter().map(|(name, _)| (name, None)),
                    first_body_read,
                    first_guard,
                    reads,
                );
                Ok(())
            }
            SyntaxTerm::Apply {
                function,
                arguments,
            } => {
                self.expression(function, reads)?;
                for argument in arguments {
                    self.expression(argument, reads)?;
                }
                Ok(())
            }

            SyntaxTerm::TypeOf(_) | SyntaxTerm::TypeValue(_) | SyntaxTerm::IntegerLiteral(_) => {
                Ok(())
            }
            SyntaxTerm::CUnary {
                op: CUnaryOp::Load | CUnaryOp::TypedLoad(_),
                ..
            }
            | SyntaxTerm::MemoryLoad { .. } => {
                let load = match self.matchable(expression, expression) {
                    Err(_) if self.contract.is_some() => {
                        // The address reads what it reads; the load itself is
                        // of a state its own pointer may select.
                        let (SyntaxTerm::MemoryLoad { pointer, .. }
                        | SyntaxTerm::CUnary {
                            operand: pointer, ..
                        }) = expression
                        else {
                            unreachable!("matched as a load above");
                        };
                        self.expression(pointer, reads)?;
                        Self::unmatched(expression, argument_names_recorded_state(pointer), reads);
                        return Ok(());
                    }
                    load => load?,
                };
                self.program_reads(expression, &load, reads);
                Ok(())
            }
            // An address reads what forming it reads, not the place it names.
            SyntaxTerm::CUnary {
                op: CUnaryOp::AddressOf { .. } | CUnaryOp::CheckedObjectAddress(_),
                ..
            } if self.contract.is_some()
                && let Some(address) = contract_expression_as_program_expression(expression) =>
            {
                self.bare_reads(&address, reads);
                Ok(())
            }
            SyntaxTerm::CUnary { operand: inner, .. } | SyntaxTerm::Negate(inner) => {
                self.expression(inner, reads)
            }
            SyntaxTerm::Binding(name) => {
                if name == "result" {
                    self.decided_by_state();
                }
                Ok(())
            }
            SyntaxTerm::AlgebraicVariable { .. } => Ok(()),
            SyntaxTerm::AlgebraicConstructor { arguments, .. } => {
                for argument in arguments {
                    self.expression(argument, reads)?;
                }
                Ok(())
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                self.expression(scrutinee, reads)?;
                for arm in arms {
                    let (first_body_read, first_guard) = (reads.len(), self.guards());
                    self.expression(&arm.body, reads)?;
                    self.leave(
                        arm.bindings.iter().map(|name| (name, None)),
                        first_body_read,
                        first_guard,
                        reads,
                    );
                }
                Ok(())
            }
            SyntaxTerm::SequenceLiteral(elements) => {
                for element in elements {
                    self.expression(element, reads)?;
                }
                Ok(())
            }
            SyntaxTerm::SequenceConcat(left, right) => {
                self.expression(left, reads)?;
                self.expression(right, reads)
            }
            SyntaxTerm::QualifiedC { lowered, .. }
            | SyntaxTerm::ProgramExpression(lowered)
            | SyntaxTerm::Field { lowered, .. } => {
                self.program_reads(expression, lowered, reads);
                Ok(())
            }
            SyntaxTerm::ProgramBinding(name) => {
                self.bare_reads(&ProgramExpression::Variable(name.clone().into()), reads);
                Ok(())
            }
            SyntaxTerm::ResourceWildcard => Err(ClickError::new(format!(
                "`_` is only valid inside a `count(...)` resource pattern in resource `{resource_name}`"
            ))),
            SyntaxTerm::ResourceCount(resource) => {
                self.decided_by_state();
                let ResourceClause::Declared { arguments, .. } = resource.as_ref() else {
                    return Err(ClickError::new(format!(
                        "`count(...)` inside resource `{resource_name}` expects a declared resource"
                    )));
                };
                for argument in arguments {
                    if !matches!(argument, SyntaxTerm::ResourceWildcard) {
                        self.expression(argument, reads)?;
                    }
                }
                Ok(())
            }
            SyntaxTerm::Old(inner) if self.contract.is_some() => {
                self.recorded(None, reads, |collector, reads| {
                    collector.expression(inner, reads)
                })
            }
            SyntaxTerm::At {
                selector,
                expression,
            } if self.contract.is_some() => {
                self.recorded(Some(selector), reads, |collector, reads| {
                    collector.expression(expression, reads)
                })
            }
            SyntaxTerm::Exact(inner) if self.contract.is_some() => self.expression(inner, reads),
            SyntaxTerm::Old(_) => Err(ClickError::new(format!(
                "`old(...)` is not available inside resource `{resource_name}` fact"
            ))),
            SyntaxTerm::At { .. } => Err(ClickError::new(format!(
                "`at(...)` is not available inside resource `{resource_name}` fact"
            ))),
            SyntaxTerm::Exact(_) => Err(ClickError::new(format!(
                "`exact(...)` is not available inside resource `{resource_name}` fact"
            ))),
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
            | SyntaxTerm::BitwiseXor(left, right) => {
                self.expression(left, reads)?;
                self.expression(right, reads)
            }
            SyntaxTerm::BitwiseNot(expression) => self.expression(expression, reads),
            SyntaxTerm::Index(base, index) => {
                self.expression(base, reads)?;
                let before_index = self.collected(reads);
                self.expression(index, reads)?;
                let (written_base, (base, at_entry)) = if self.contract.is_some() {
                    (base, Self::without_recorded_state(base))
                } else {
                    (base, (base.as_ref(), false))
                };
                // An index read in another state than the array has a value
                // that state alone gives it.
                let unplaced = at_entry
                    && (!self.as_at_entry(before_index, reads) || !names_only_entry(written_base));
                let (base, index) = match (
                    self.matchable(base, expression),
                    self.matchable(index, expression),
                ) {
                    (Ok(base), Ok(index)) => (base, index),
                    _ if self.contract.is_some() => {
                        let at_entry = at_entry || contains_state_selector(base);
                        Self::unmatched(expression, at_entry, reads);
                        return Ok(());
                    }
                    (base, index) => (base?, index?),
                };
                reads.push(ResourceFactRead {
                    expression: describe_contract_expression(expression),
                    base,
                    written_index: describe_program_expression(&index),
                    index,
                    enclosing_range: None,
                    extent: None,
                    dimension: None,
                    position: "fact",
                    claimed_range: None,
                    at_entry,
                    array_object: false,
                    guard: self.guard(),
                    unplaced,
                });
                Ok(())
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let (guard, first) = (self.guard(), self.collected(reads));
                self.chain(condition, true, reads)?;
                let as_at_entry = self.as_at_entry(first, reads);
                self.expression(then_branch, reads)?;
                self.restore_guard(guard);
                self.guarded(condition, false, as_at_entry);
                self.expression(else_branch, reads)?;
                self.restore_guard(guard);
                Ok(())
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                self.expression(initial, reads)?;
                if self.contract.is_some() {
                    return self.over_range(start, end, item, reads, |collector, reads| {
                        let (first_body_read, first_guard) = (reads.len(), collector.guards());
                        collector.expression(body, reads)?;
                        collector.leave([(accumulator, None)], first_body_read, first_guard, reads);
                        Ok(())
                    });
                }
                self.expression(start, reads)?;
                self.expression(end, reads)?;
                let (first_body_read, first_guard) = (reads.len(), self.guards());
                self.expression(body, reads)?;
                self.leave(
                    [(accumulator, None), (item, None)],
                    first_body_read,
                    first_guard,
                    reads,
                );
                Ok(())
            }
            SyntaxTerm::Let {
                name, value, body, ..
            } => {
                self.expression(value, reads)?;
                let (first_body_read, first_guard) = (reads.len(), self.guards());
                self.expression(body, reads)?;
                self.leave([(name, None)], first_body_read, first_guard, reads);
                Ok(())
            }
            SyntaxTerm::ArrayIndex {
                base,
                indexes,
                array_type,
                lowered,
            } => {
                // An array member is read as the whole array object, so its
                // cover holds every element. Each subscript must then stay in
                // its own dimension, or the access leaves that object. Any
                // other base does not read the array, so the flattened access
                // itself needs a cover.
                let whole_array = matches!(
                    contract_expression_as_program_expression(base),
                    Some(ProgramExpression::TypedLoad { value_type, .. })
                        if value_type == *array_type && value_type.array_parts().is_some()
                );
                if !whole_array || self.contract.is_some() {
                    self.program_reads(expression, lowered, reads);
                    return Ok(());
                }
                self.expression(base, reads)?;
                let mut remaining = Some(*array_type);
                for subscript in indexes {
                    self.expression(subscript, reads)?;
                    let index = self.matchable(subscript, expression)?;
                    let parts = remaining.and_then(ProgramType::array_parts);
                    remaining = parts.map(|(element, _)| element);
                    reads.push(ResourceFactRead {
                        base: index.clone(),
                        written_index: describe_program_expression(&index),
                        index,
                        expression: describe_contract_expression(expression),
                        enclosing_range: None,
                        extent: None,
                        // A subscript past the array's rank selects nothing.
                        dimension: Some(parts.map_or(0, |(_, length)| length)),
                        position: "fact",
                        claimed_range: None,
                        at_entry: false,
                        array_object: false,
                        guard: 0,
                        unplaced: false,
                    });
                }
                Ok(())
            }
            SyntaxTerm::MethodCall {
                receiver,
                arguments,
                ..
            } => {
                for expression in std::iter::once(receiver.as_ref()).chain(arguments) {
                    self.expression(expression, reads)?;
                }
                Ok(())
            }
            SyntaxTerm::Call { name, arguments } => {
                for argument in arguments {
                    self.expression(argument, reads)?;
                }
                let Some(definition) = (self.click_function)(name) else {
                    return Ok(());
                };
                if self.visited_functions.read_free.contains(name) {
                    return Ok(());
                }
                if self.visited_functions.active.contains(name) {
                    if self.contract.is_some() {
                        Self::unmatched(expression, contains_state_selector(expression), reads);
                        return Ok(());
                    }
                    return Err(ClickError::new(format!(
                        "resource `{resource_name}` fact cannot use recursive function `{name}`"
                    )));
                }
                self.visited_functions.active.push(name.clone());
                if !self.visited_functions.reads_memory.contains(name) {
                    #[cfg(test)]
                    {
                        self.visited_functions.body_inspections += 1;
                    }
                    // Inspect the written body with its formal parameters before
                    // substitution. Caller argument reads were collected above.
                    // This prevents f(f(x)) from being mistaken for recursion and
                    // avoids duplicating a read-free argument inside every body.
                    // A primitive operation's value is a pure function of its
                    // arguments: it reads no memory of its own.
                    let Some(definition_body) = definition.body() else {
                        self.visited_functions.read_free.insert(name.clone());
                        self.visited_functions.active.pop();
                        return Ok(());
                    };
                    let mut body_reads = Vec::new();
                    let before = self.collected(&body_reads);
                    let result = self.expression(definition_body, &mut body_reads);
                    if let Err(error) = result {
                        self.visited_functions.active.pop();
                        return Err(error);
                    }
                    let fixed =
                        self.collected(&body_reads).decided_by_state == before.decided_by_state;
                    if body_reads.is_empty() && fixed {
                        self.visited_functions.read_free.insert(name.clone());
                        self.visited_functions.active.pop();
                        return Ok(());
                    }
                    self.visited_functions.reads_memory.insert(name.clone());
                }
                let substitutions: BTreeMap<_, _> = definition
                    .parameters()
                    .iter()
                    .zip(arguments)
                    .map(|(parameter, argument)| (parameter.binding_name(), argument.clone()))
                    .collect();
                let Some(definition_body) = definition.body() else {
                    return Ok(());
                };
                let body = substitute_contract_expression(definition_body, &substitutions).map_err(
                |message| {
                    ClickError::new(format!(
                        "resource `{resource_name}` fact could not inspect function `{name}`: {message}"
                    ))
                },
            )?;
                let result = self.expression(&body, reads);
                self.visited_functions.active.pop();
                result
            }
        }
    }
}

/// Whether every state the head of `base` names is the function's entry.
fn names_only_entry(base: &SyntaxTerm) -> bool {
    let mut base = base;
    loop {
        base = match base {
            SyntaxTerm::Old(inner) => inner,
            SyntaxTerm::At {
                selector: ProgramPointSelector::ProgramPoint(point),
                expression,
            } if point.region == CodeRegionRef::Function
                && point.kind == ProgramPointKind::Entry =>
            {
                expression
            }
            SyntaxTerm::At { .. } => return false,
            _ => return true,
        };
    }
}

/// The index interval a quantified fact's guard confines its binder to. An
/// unsigned binder's lower bound is its type's zero when the guard states
/// none: `k < len` over `k: uint64` confines `k` to `0u64..len`. The upper
/// bound must still come from the guard.
fn quantified_index_interval(
    body: &SyntaxProposition,
    name: &SurfaceBinder,
    binder_type: &ClickType,
) -> Option<QuantifiedIndexRange> {
    let SyntaxProposition::Implies(antecedent, _) = body else {
        return None;
    };
    fn visit(
        proposition: &SyntaxProposition,
        name: &SurfaceBinder,
        lower: &mut Option<GuardBound>,
        upper: &mut Option<GuardBound>,
    ) {
        match proposition {
            SyntaxProposition::And(left, right) => {
                visit(left, name, lower, upper);
                visit(right, name, lower, upper);
            }
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } => {
                // A comparison of two exact observations bounds the index as
                // the native comparison of the observed values does:
                // `to_integer(k) < to_integer(len + 1u64)` is `k < len + 1u64`.
                fn observed(expression: &SyntaxTerm) -> Option<&SyntaxTerm> {
                    match expression {
                        SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
                            match arguments.as_slice() {
                                [argument] => Some(argument),
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                }
                let (left, right, exact) = match (observed(left), observed(right)) {
                    (Some(left), Some(right)) => (left, right, true),
                    _ => (left, right, false),
                };
                let bound = |side: &SyntaxTerm| {
                    contract_expression_as_program_expression(side)
                        .map(|value| GuardBound { value, exact })
                };
                let variable =
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.kernel_name()));
                match operator {
                    ComparisonOperator::LessEqual if right == &variable => {
                        *lower = bound(left);
                    }
                    ComparisonOperator::GreaterEqual if left == &variable => {
                        *lower = bound(right);
                    }
                    ComparisonOperator::LessThan if left == &variable => {
                        *upper = bound(right);
                    }
                    ComparisonOperator::GreaterThan if right == &variable => {
                        *upper = bound(left);
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    let mut lower = None;
    let mut upper = None;
    visit(antecedent, name, &mut lower, &mut upper);
    let start = lower.or_else(|| {
        Some(GuardBound {
            value: unsigned_binder_zero(binder_type)?,
            exact: true,
        })
    })?;
    let index = crate::kernel::MachineIntegerType::from_program_type(
        binder_type.interface_type()?.to_kernel_type(),
    )?;
    Some(QuantifiedIndexRange {
        start,
        end: upper?,
        index: QuantifiedIndexType::Declared(index),
    })
}

/// The zero of an unsigned binder's type, spelled as the matching typed
/// literal, or `None` for a type whose values may be negative.
fn unsigned_binder_zero(binder_type: &ClickType) -> Option<ProgramExpression> {
    let value = match binder_type.interface_type()? {
        InterfaceType::UInt8 => crate::kernel::uint8(0),
        InterfaceType::UInt32 => crate::kernel::uint32(0),
        InterfaceType::UInt64(_) => {
            return Some(crate::kernel::program_expression::uint64_literal(0));
        }
        _ => return None,
    };
    Some(ProgramExpression::value(value))
}

fn collect_resource_fact_reads_from_contract_segment(
    segment: &ContractSegment,
    reads: &mut Vec<ResourceFactRead>,
) {
    for expression in [&segment.base, &segment.start, &segment.end] {
        collect_resource_fact_reads_from_program_expression(expression, reads);
    }
}

fn collect_resource_fact_reads_from_program_expression(
    expression: &ProgramExpression,
    reads: &mut Vec<ResourceFactRead>,
) {
    // Taking an address does not read the addressed place, but forming the
    // address reads whatever its operands do: `&(*pp)[1]` loads `*pp`. For
    // actual reads, record the operands before the enclosing access.
    if let ProgramExpression::AddressOf(place) | ProgramExpression::CheckedObjectAddress(_, place) =
        expression
    {
        crate::kernel::program_expression::for_each_child(place, |operand| {
            collect_resource_fact_reads_from_program_expression(operand, reads)
        });
        return;
    }
    crate::kernel::program_expression::for_each_child(expression, |child| {
        collect_resource_fact_reads_from_program_expression(child, reads)
    });
    reads.extend(direct_memory_read(expression));
}

/// The read that evaluating `expression` makes itself, besides its operands'.
fn direct_memory_read(expression: &ProgramExpression) -> Option<ResourceFactRead> {
    let (base, index, extent) = match expression {
        ProgramExpression::Load(pointer) => (pointer, None, None),
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            ..
        } => (
            pointer,
            None,
            Some(crate::kernel::AccessExtent::of_type(*value_type)),
        ),
        ProgramExpression::Index(base, index) => (base, Some(index.as_ref()), None),
        _ => return None,
    };
    let index = index
        .cloned()
        .unwrap_or_else(|| ProgramExpression::value(crate::kernel::int32(0)));
    Some(ResourceFactRead {
        base: base.as_ref().clone(),
        written_index: describe_program_expression(&index),
        index,
        expression: describe_program_expression(expression),
        enclosing_range: None,
        extent,
        dimension: None,
        position: "fact",
        claimed_range: None,
        at_entry: false,
        array_object: matches!(
            expression,
            ProgramExpression::TypedLoad { value_type, .. } if value_type.array_parts().is_some()
        ),
        guard: 0,
        unplaced: false,
    })
}

/// Collect what forming a clause's `base` address reads: every pointer loaded
/// on the way. An array inside an object is the exception, because naming it,
/// or a row of it, gives its address and reads nothing: `s->cells` reads `s`'s
/// memory no more than `&s->cells[0]` does.
fn collect_clause_base_reads(base: &ProgramExpression, reads: &mut Vec<ResourceFactRead>) {
    fn array_type(expression: &ProgramExpression) -> Option<ProgramType> {
        let value_type = match expression {
            ProgramExpression::TypedLoad { value_type, .. } => *value_type,
            ProgramExpression::Index(array, _) => array_type(array)?.array_parts()?.0,
            _ => return None,
        };
        value_type.array_parts().is_some().then_some(value_type)
    }
    let (place, read) = match base {
        ProgramExpression::AddressOf(place) | ProgramExpression::CheckedObjectAddress(_, place) => {
            (place.as_ref(), None)
        }
        _ if array_type(base).is_some() => (base, None),
        _ => (base, direct_memory_read(base)),
    };
    crate::kernel::program_expression::for_each_child(place, |operand| {
        collect_clause_base_reads(operand, reads)
    });
    reads.extend(read);
}

/// The memory clauses among `clauses`, by the base and index of the first cell
/// each names. `owns q[i]`, held as one cell at `&q[i]`, names `q` at `i`.
fn clauses_by_first_cell(
    clauses: &[ResourceClause],
) -> BTreeMap<(&ProgramExpression, &ProgramExpression), &ResourceClause> {
    let zero = crate::kernel::program_expression::int32_literal(0);
    clauses
        .iter()
        .filter_map(|clause| {
            let (ResourceClause::OwnMemory(memory) | ResourceClause::ViewMemory(memory)) = clause
            else {
                return None;
            };
            let cell = match &memory.base {
                ProgramExpression::AddressOf(place) if memory.start == zero => match &**place {
                    ProgramExpression::Index(base, index) => (&**base, &**index),
                    _ => return None,
                },
                base => (base, &memory.start),
            };
            Some((cell, clause))
        })
        .collect()
}

fn collect_conjuncts<'a>(
    proposition: &'a SyntaxProposition,
    conjuncts: &mut HashSet<&'a SyntaxProposition>,
) {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        if let SyntaxProposition::And(left, right) = proposition {
            pending.extend([left.as_ref(), right.as_ref()]);
        } else {
            conjuncts.insert(proposition);
        }
    }
}

/// `clauses`, each followed by the memory its resource owns outright: the plain
/// memory clauses of its body, at the arguments the clause passes, and those of
/// the resources that body owns. A guarded body holds them only when its guard
/// does, so every conjunct of the guard must be among `stated`, what the owner
/// itself states. A body with fields or witnesses names values its owner
/// cannot, and is not entered. A recursive resource has no last level, so the
/// walk stops at a fixed depth and size: stopping early only leaves a read
/// uncovered.
fn with_nested_memory(
    clauses: Vec<ResourceClause>,
    stated: &HashSet<&SyntaxProposition>,
    definitions: &BTreeMap<&str, &ResourceDefinition>,
) -> Vec<ResourceClause> {
    const DEPTH: usize = 4;
    let mut budget = 64;
    let mut all = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut pending = vec![(clause.clone(), 0)];
        all.push(clause);
        while let Some((clause, depth)) = pending.pop() {
            let ResourceClause::Declared {
                access: ResourceAccessMode::Own,
                name,
                arguments,
                resource_type_arguments,
                resource_arguments,
                ..
            } = &clause
            else {
                continue;
            };
            let Some(definition) = definitions.get(name.as_str()) else {
                continue;
            };
            let Some(body) = definition.composite_body().filter(|body| {
                resource_type_arguments.is_empty()
                    && resource_arguments.is_empty()
                    && body.matched.is_none()
                    && body.fields.is_empty()
                    && body.witnesses.is_empty()
            }) else {
                continue;
            };
            let names = definition
                .parameters()
                .iter()
                .map(|it| it.name().to_owned());
            let substitutions: BTreeMap<String, SyntaxTerm> =
                names.zip(arguments.iter().cloned()).collect();
            if let Some(guard) = &body.condition {
                let Ok(guard) =
                    crate::surface::lowering::substitute_click_proposition(guard, &substitutions)
                else {
                    continue;
                };
                let mut needed = HashSet::new();
                collect_conjuncts(&guard, &mut needed);
                if !needed.is_subset(stated) {
                    continue;
                }
            }
            for contained in body.contains().iter().take(budget) {
                budget -= 1;
                match crate::surface::verification::substitute_resource_clause_for_summary(
                    contained,
                    &substitutions,
                ) {
                    Ok(
                        memory @ (ResourceClause::OwnMemory(_)
                        | ResourceClause::MemoryAggregate {
                            access: ResourceAccessMode::Own,
                            ..
                        }),
                    ) => all.push(memory),
                    Ok(child @ ResourceClause::Declared { .. }) if depth < DEPTH => {
                        pending.push((child, depth + 1));
                    }
                    _ => {}
                }
            }
        }
    }
    all
}

/// Whether `segment` is the whole object a typed read at its base reaches,
/// `(p as *u8)[0u64..n]` with `n` the read's extent: a field of a symbolic
/// layout, or a value of abstract type, held whole.
fn object_segment_covers_typed_read(segment: &ContractSegment, read: &ResourceFactRead) -> bool {
    let (Some(start), Some(end), Some(extent)) = (
        segment
            .start
            .machine_word(crate::kernel::MachineIntegerType::UInt64),
        segment
            .end
            .machine_word(crate::kernel::MachineIntegerType::UInt64),
        read.extent,
    ) else {
        return false;
    };
    // A byte range's base, written `(p as *u8)` or, for a symbolic object or
    // field, `p` itself.
    let base = match &segment.base {
        ProgramExpression::Cast {
            expression,
            target_type: ProgramType::Pointer(interned!(ProgramType::UInt8)),
            ..
        } => expression.as_ref(),
        base => base,
    };
    if read
        .index
        .machine_word(crate::kernel::MachineIntegerType::Int32)
        .and_then(|word| word.word32_constant())
        != Some(0)
        || start.uint64_constant() != Some(0)
    {
        return false;
    }
    if *base == read.base {
        return end
            .same_predicate_operand(crate::kernel::MachineOperandView::Shared(&extent.term()));
    }
    // A field's read inside the whole object of its symbolic layout, by the
    // layout's rule: `p + offsetof(L, f)` reaching no further than `f`, in
    // `(p as *u8)[0u64..sizeof(L)]`.
    let ProgramExpression::PointerOffsetBytes {
        pointer,
        bytes: crate::kernel::LayoutOffset::Field(layout, field),
    } = &read.base
    else {
        return false;
    };
    **pointer == *base
        && end.same_predicate_operand(crate::kernel::MachineOperandView::Shared(
            &layout.size_term(),
        ))
        && layout.within_field(*field, extent)
}

fn analyze_resource_fact_read_authority(
    read: &ResourceFactRead,
    contained: &[ResourceClause],
    assumptions: &PureFactContext,
    contract_environment: ContractEnvironment<'_>,
    at: &crate::kernel::ProgramPoint,
    spec_definitions: SpecDefinitions<'_>,
) -> ResourceFactReadAuthorityAnalysis {
    let mut notes = Vec::new();
    if let Some(length) = read.dimension {
        let [start, end] = [0, length].map(crate::kernel::program_expression::int32_literal);
        let within = |required: RequiredCells<'_>| {
            symbolic_segment_covers(
                &start,
                &end,
                required,
                assumptions,
                contract_environment,
                at,
                spec_definitions,
            )
        };
        let covered = constant_segment_covers_index(&start, &end, &read.index)
            || within(RequiredCells::Index(&read.index))
            || evaluated_index_is_inside_dimension(
                &read.index,
                length,
                assumptions,
                contract_environment,
                at,
            )
            || read
                .enclosing_range
                .as_ref()
                .is_some_and(|range| within(RequiredCells::Guarded(range)));
        if !covered {
            notes.push(format!(
                "the available scalar facts do not prove that subscript `{}` is inside its dimension `0..{length}`",
                read.written_index
            ));
        }
        return ResourceFactReadAuthorityAnalysis { covered, notes };
    }
    for resource in contained {
        let (segment, access) = match resource {
            ResourceClause::OwnMemory(segment) => (segment, "owned"),
            ResourceClause::ViewMemory(segment) => (segment, "viewed"),
            _ => {
                notes.push(format!(
                    "`{}` is not a memory resource with read authority",
                    describe_resource_clause(resource)
                ));
                continue;
            }
        };
        let resource_description = describe_resource_clause(resource);
        if segment.state != ContractSegmentState::Current {
            notes.push(format!(
                "`{resource_description}` is not a current-state {access} memory resource"
            ));
            continue;
        }
        if read.claimed_range.is_none() && object_segment_covers_typed_read(segment, read) {
            return ResourceFactReadAuthorityAnalysis {
                covered: true,
                notes,
            };
        }
        if let Some((start, end)) = &read.claimed_range {
            if segment.base == read.base
                && ((segment.start == *start && segment.end == *end)
                    || symbolic_segment_covers(
                        &segment.start,
                        &segment.end,
                        RequiredCells::Range(start, end),
                        assumptions,
                        contract_environment,
                        at,
                        spec_definitions,
                    ))
            {
                return ResourceFactReadAuthorityAnalysis {
                    covered: true,
                    notes,
                };
            }
            notes.push(format!(
                "`{resource_description}` does not prove coverage of `{}`",
                read.written_index
            ));
            continue;
        }
        // Matching indices prove coverage only in the same units. A
        // typed load can read a pointer through a byte-addressed base.
        let same_cells = segment.base == read.base
            && match read.extent {
                None => true,
                Some(crate::kernel::AccessExtent::Bytes(bytes)) => {
                    bytes != 0 && segment.stored_element_width() == Some(bytes)
                }
                Some(crate::kernel::AccessExtent::Object(_)) => false,
            };
        if same_cells && constant_segment_covers_index(&segment.start, &segment.end, &read.index) {
            return ResourceFactReadAuthorityAnalysis {
                covered: true,
                notes,
            };
        }
        if same_cells {
            if read.enclosing_range.as_ref().is_some_and(|range| {
                symbolic_segment_covers(
                    &segment.start,
                    &segment.end,
                    RequiredCells::Guarded(range),
                    assumptions,
                    contract_environment,
                    at,
                    spec_definitions,
                )
            }) {
                return ResourceFactReadAuthorityAnalysis {
                    covered: true,
                    notes,
                };
            }
            if symbolic_segment_covers(
                &segment.start,
                &segment.end,
                RequiredCells::Index(&read.index),
                assumptions,
                contract_environment,
                at,
                spec_definitions,
            ) {
                return ResourceFactReadAuthorityAnalysis {
                    covered: true,
                    notes,
                };
            }
            notes.push(format!(
                "`{resource_description}` has the right base, but the available scalar facts do not prove `{}` <= `{}` < `{}`",
                describe_program_expression(&segment.start),
                read.written_index,
                describe_program_expression(&segment.end)
            ));
            continue;
        }
        if evaluated_segment_covers_resource_fact_read(
            segment,
            read,
            assumptions,
            contract_environment,
            at,
        ) {
            return ResourceFactReadAuthorityAnalysis {
                covered: true,
                notes,
            };
        }
        notes.push(format!(
            "`{resource_description}` does not prove coverage of `{}`",
            read.expression
        ));
    }
    notes.extend(converted_guard_note(
        read,
        contract_environment,
        at,
        spec_definitions,
    ));
    ResourceFactReadAuthorityAnalysis {
        covered: false,
        notes,
    }
}

/// Why a guard that looks like it bounds the index does not, for a refusal.
fn converted_guard_note(
    read: &ResourceFactRead,
    contract_environment: ContractEnvironment<'_>,
    at: &crate::kernel::ProgramPoint,
    spec_definitions: SpecDefinitions<'_>,
) -> Option<String> {
    let range = read.enclosing_range.as_ref()?;
    let state = ExecutionState::at_point(at);
    let [start, end] = [&range.start, &range.end].map(|bound| {
        captured_segment_bound(&bound.value, contract_environment, &state, spec_definitions)
    });
    let index = &read.written_index;
    Some(match converted_guard(range, &start?, &end?)? {
        ConvertedGuard::Start => format!(
            "the guard compares `{index}` as unsigned with `{}`, which a negative `{index}` passes; write a signed lower bound such as `0 <= {index}`",
            describe_program_expression(&range.start.value)
        ),
        ConvertedGuard::End => {
            let end = describe_program_expression(&range.end.value);
            format!(
                "the guard compares `{index}` with `{end}` as unsigned, where a negative `{end}` is large; state `fact 0 <= {end};` first or write `to_integer({index}) < to_integer({end})`"
            )
        }
    })
}

fn resource_fact_read_authority_error(
    resource_name: &str,
    read: &ResourceFactRead,
    analysis: &ResourceFactReadAuthorityAnalysis,
    scalar_assumptions: &[ResourceFactScalarAssumption],
) -> String {
    let claim = if read.claimed_range.is_some() {
        "claims"
    } else {
        "reads"
    };
    let mut lines = vec![format!(
        "resource `{resource_name}` {} {claim} `{}` without a covering contained memory resource with current read authority",
        read.position, read.expression
    )];
    if analysis.notes.is_empty() {
        lines.push("note: the composite body contains no resources to consider".to_string());
    } else {
        lines.push("note: contained resource coverage considered:".to_string());
        lines.extend(analysis.notes.iter().map(|note| format!("  - {note}")));
    }
    if scalar_assumptions.is_empty() {
        lines.push(
            "note: no scalar fact assumptions were available to prove symbolic coverage"
                .to_string(),
        );
    } else {
        lines.push(format!(
            "note: scalar fact assumptions available: {}",
            scalar_assumptions
                .iter()
                .map(|assumption| assumption.source.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    lines.join("\n")
}

/// Whether the body's facts put `index`, evaluated under those facts, inside
/// `0..length`. They can be what shows that computing it does not overflow.
fn evaluated_index_is_inside_dimension(
    index: &ProgramExpression,
    length: u32,
    assumptions: &PureFactContext,
    contract_environment: ContractEnvironment<'_>,
    at: &crate::kernel::ProgramPoint,
) -> bool {
    let state = ExecutionState::at_point(at);
    let evaluate = |expression: &ProgramExpression| {
        crate::surface::proof::evaluate_program_expression_through_kernel(
            expression,
            assumptions,
            contract_environment,
            &state,
            None,
        )
        .ok()
    };
    let [start, end] = [0, length].map(crate::kernel::program_expression::int32_literal);
    let (Some(start), Some(end), Some(index)) = (evaluate(&start), evaluate(&end), evaluate(index))
    else {
        return false;
    };
    let word = |value| match crate::kernel::ExecutionValue::written_machine(value)? {
        (crate::kernel::MachineIntegerType::Int32, word) => Some(word),
        _ => None,
    };
    let (Some(start), Some(end), Some(index)) = (word(&start), word(&end), word(&index)) else {
        return false;
    };
    [
        (crate::kernel::CompareRelation::LessEqual, start, index),
        (crate::kernel::CompareRelation::LessThan, index, end),
    ]
    .into_iter()
    .all(|(relation, left, right)| {
        let bound = crate::kernel::StoredConditionTerm::signed_word32_comparison_views(
            relation, left, right,
        );
        assumptions.decide_boolean_operand(bound.producer_view()) == Some(true)
    })
}

fn evaluated_segment_covers_resource_fact_read(
    segment: &ContractSegment,
    read: &ResourceFactRead,
    assumptions: &PureFactContext,
    contract_environment: ContractEnvironment<'_>,
    at: &crate::kernel::ProgramPoint,
) -> bool {
    let state = ExecutionState::at_point(at);
    let evaluate = |expression: &ProgramExpression| {
        crate::surface::proof::evaluate_program_expression_through_kernel(
            expression,
            assumptions,
            contract_environment,
            &state,
            None,
        )
    };
    let Some(stride) = segment
        .stored_element_width()
        .or_else(|| evaluate(&segment.base).ok()?.program_type().pointee_width())
        .filter(|&width| width != 0)
    else {
        return false;
    };
    let Ok(segment) =
        evaluate_segment_bounds(segment, assumptions, contract_environment, &state, stride)
    else {
        return false;
    };
    let Ok(read_base) = evaluate(&read.base) else {
        return false;
    };
    let width = match read.extent {
        Some(crate::kernel::AccessExtent::Bytes(bytes)) => bytes,
        Some(crate::kernel::AccessExtent::Object(_)) => return false,
        None => match read_base.program_type().pointee_width() {
            Some(bytes) => bytes,
            None => return false,
        },
    };
    if width == 0 {
        return false;
    }
    let Some(read_base) = read_base.pointer() else {
        return false;
    };
    let Ok(index) = evaluate(&read.index) else {
        return false;
    };
    let Some((crate::kernel::MachineIntegerType::Int32, word)) = index.written_machine() else {
        return false;
    };
    let read_pointer = offset_pointer_by_elements(read_base.address().clone(), word, width);
    if let Some(covered) = segment.range.constant_byte_access(&read_pointer, width) {
        return covered;
    }
    width <= stride && segment_contains_pointer(&segment, &read_pointer, assumptions)
}

/// Segment bounds accept C integer operands through 64 bits, including a Bool
/// promoted for comparison. Retain each proof-time value until both orders are checked.
fn captured_segment_bound(
    expression: &ProgramExpression,
    environment: ContractEnvironment<'_>,
    state: &ExecutionState,
    definitions: SpecDefinitions<'_>,
) -> Option<crate::kernel::ExecutionValue> {
    let bound = crate::surface::proof::evaluate_fixed_state_program_value(
        &SyntaxTerm::ProgramExpression(expression.clone()),
        &PureFactContext::new(),
        environment,
        Default::default(),
        FixedStateFrame::new(state, state, None, &RecordedStates::new()),
        definitions,
        &BTreeSet::new(),
    )
    .ok()?;
    let ty = bound.program_type();
    (ty == ProgramType::Bool
        || crate::kernel::MachineIntegerType::from_program_type(ty)
            .is_some_and(|format| format.bits() <= 64))
    .then_some(bound)
}

/// `left operator right` between the values of two segment bounds or indices.
/// A comparison converts its operands as C does, which changes the value of a
/// negative signed operand compared as unsigned, so each such operand is also
/// required to be nonnegative: `p[x]` at `x == -2` is outside `p[0u32..n]`
/// even where `(x as uint32) < n`.
fn segment_values_in_order(
    zero: &crate::kernel::ExecutionValue,
    left: &crate::kernel::ExecutionValue,
    operator: KernelComparisonOperator,
    right: &crate::kernel::ExecutionValue,
) -> Option<Proposition> {
    // A Bool promotes to `int32`.
    let format = |value: &crate::kernel::ExecutionValue| {
        crate::kernel::MachineIntegerType::from_program_type(value.program_type())
            .unwrap_or(crate::kernel::MachineIntegerType::Int32)
    };
    let common = crate::kernel::machine_integer::conversion::usual_arithmetic_format(
        format(left),
        format(right),
    )?;
    let mut order = left.comparison(operator, right).ok().flatten()?;
    for operand in [left, right] {
        if !common.is_signed() && format(operand).is_signed() {
            let nonnegative = zero
                .comparison(KernelComparisonOperator::LessEqual, operand)
                .ok()
                .flatten()?;
            order = Proposition::And(Box::new(nonnegative), Box::new(order));
        }
    }
    Some(order)
}

/// The bound whose comparison with the index may convert a negative value. A
/// guard compares as C does, so a negative operand compared as unsigned counts
/// as a large value: `0u32 <= k` admits `k: int32` at `-2`, and at `x == -1`,
/// `k < x` admits nearly every `k: uint32`. Any other conversion leaves
/// `start <= k < end` true of the values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ConvertedGuard {
    /// The index is converted, so `start` bounds nothing.
    Start,
    /// `end` is converted, which changes nothing when it is nonnegative.
    End,
}

fn converted_guard(
    range: &QuantifiedIndexRange,
    start: &crate::kernel::ExecutionValue,
    end: &crate::kernel::ExecutionValue,
) -> Option<ConvertedGuard> {
    use crate::kernel::MachineIntegerType;
    // A Bool promotes to `int32`.
    let [start_format, end_format] = [start, end].map(|value| {
        MachineIntegerType::from_program_type(value.program_type())
            .unwrap_or(MachineIntegerType::Int32)
    });
    let index = match range.index {
        QuantifiedIndexType::Declared(format) => format,
        QuantifiedIndexType::OfRangeBounds
            if [start_format, end_format].contains(&MachineIntegerType::UInt64) =>
        {
            MachineIntegerType::UInt64
        }
        QuantifiedIndexType::OfRangeBounds => MachineIntegerType::Int32,
    };
    let compared_as_unsigned = |bound: MachineIntegerType| {
        crate::kernel::machine_integer::conversion::usual_arithmetic_format(index, bound)
            .is_none_or(|common| !common.is_signed())
    };
    if !range.start.exact && index.is_signed() && compared_as_unsigned(start_format) {
        Some(ConvertedGuard::Start)
    } else if !range.end.exact && end_format.is_signed() && compared_as_unsigned(end_format) {
        Some(ConvertedGuard::End)
    } else {
        None
    }
}

/// The cells a read needs covered: one index, a range, or all a guard admits.
#[derive(Clone, Copy)]
enum RequiredCells<'a> {
    Index(&'a ProgramExpression),
    Range(&'a ProgramExpression, &'a ProgramExpression),
    Guarded(&'a QuantifiedIndexRange),
}

fn symbolic_segment_covers(
    available_start: &ProgramExpression,
    available_end: &ProgramExpression,
    required: RequiredCells<'_>,
    assumptions: &PureFactContext,
    contract_environment: ContractEnvironment<'_>,
    at: &crate::kernel::ProgramPoint,
    spec_definitions: SpecDefinitions<'_>,
) -> bool {
    let state = ExecutionState::at_point(at);
    let evaluate = |expression| {
        captured_segment_bound(expression, contract_environment, &state, spec_definitions)
    };
    let Some(available_start) = evaluate(available_start) else {
        return false;
    };
    let Some(available_end) = evaluate(available_end) else {
        return false;
    };
    let Some(required_start) = evaluate(match required {
        RequiredCells::Index(start) | RequiredCells::Range(start, _) => start,
        RequiredCells::Guarded(range) => &range.start.value,
    }) else {
        return false;
    };
    // An exclusive range end may equal the available end. A single
    // index must be strictly below it, and needs only one capture.
    let end = match required {
        RequiredCells::Index(_) => None,
        RequiredCells::Range(_, end) => Some(end),
        RequiredCells::Guarded(range) => Some(&range.end.value),
    };
    let end = match end.map(evaluate) {
        Some(None) => return false,
        end => end.flatten(),
    };
    let (upper, relation) = match &end {
        Some(end) => (end, KernelComparisonOperator::LessEqual),
        None => (&required_start, KernelComparisonOperator::LessThan),
    };
    let Some(zero) = evaluate(&crate::kernel::program_expression::int32_literal(0)) else {
        return false;
    };
    let (Some(lower_bound), Some(mut upper_bound)) = (
        segment_values_in_order(
            &zero,
            &available_start,
            KernelComparisonOperator::LessEqual,
            &required_start,
        ),
        segment_values_in_order(&zero, upper, relation, &available_end),
    ) else {
        return false;
    };
    if let (RequiredCells::Guarded(range), Some(end)) = (required, &end) {
        match converted_guard(range, &required_start, end) {
            None => {}
            Some(ConvertedGuard::Start) => return false,
            Some(ConvertedGuard::End) => {
                let Some(nonnegative) = zero
                    .comparison(KernelComparisonOperator::LessEqual, end)
                    .ok()
                    .flatten()
                else {
                    return false;
                };
                upper_bound = Proposition::And(Box::new(nonnegative), Box::new(upper_bound));
            }
        }
    }
    // Segment comparisons can include nonnegativity checks for converted
    // operands. Decide each conjunct before asking search for evidence,
    // including when validating imported definitions during checked replay.
    fn checked_bound(assumptions: &PureFactContext, bound: &Proposition) -> bool {
        match bound {
            Proposition::And(left, right) => {
                checked_bound(assumptions, left) && checked_bound(assumptions, right)
            }
            _ => crate::kernel::proof::fact_reasoning::holds_by_lookup_or_decision(
                assumptions,
                bound,
            ),
        }
    }
    (checked_bound(assumptions, &lower_bound)
        || crate::kernel::search::ProofSearch::proves(assumptions, &lower_bound))
        && (checked_bound(assumptions, &upper_bound)
            || crate::kernel::search::ProofSearch::proves(assumptions, &upper_bound))
}

fn constant_segment_covers_index(
    start: &ProgramExpression,
    end: &ProgramExpression,
    index: &ProgramExpression,
) -> bool {
    let Some(start) = constant_program_expression_i64(start) else {
        return false;
    };
    let Some(end) = constant_program_expression_i64(end) else {
        return false;
    };
    let Some(index) = constant_program_expression_i64(index) else {
        return false;
    };
    start <= index && index < end
}

pub(in crate::surface) fn constant_program_expression_i64(
    expression: &ProgramExpression,
) -> Option<i64> {
    match expression {
        ProgramExpression::Value(value) => match value.value().written_machine()? {
            (crate::kernel::MachineIntegerType::Int32, word) => {
                Some(i64::from(word.written_input_view().written_word32()? as i32))
            }
            (crate::kernel::MachineIntegerType::UInt8, word) => {
                Some(i64::from(word.written_input_view().written_word32()?))
            }
            _ => None,
        },
        ProgramExpression::Add(left, right) => {
            Some(constant_program_expression_i64(left)? + constant_program_expression_i64(right)?)
        }
        ProgramExpression::Subtract(left, right) => {
            Some(constant_program_expression_i64(left)? - constant_program_expression_i64(right)?)
        }
        _ => None,
    }
}

fn declared_composite_resource_name(resource: &ResourceClause) -> Option<&str> {
    match resource {
        ResourceClause::Conditional { resource, .. } => declared_composite_resource_name(resource),
        ResourceClause::Named { resource, .. } => declared_composite_resource_name(resource),
        ResourceClause::Declared {
            kind: ResourceKind::Composite,
            name,
            ..
        } => Some(name),
        ResourceClause::Quantified { resource, .. } => declared_composite_resource_name(resource),
        ResourceClause::ViewMemory(_)
        | ResourceClause::OwnMemory(_)
        | ResourceClause::MemoryAggregate { .. }
        | ResourceClause::Declared { .. }
        | ResourceClause::Iterated(_) => None,
    }
}

fn reject_composite_resource_cycles<'a>(
    definitions: impl Iterator<Item = &'a ResourceDefinition>,
) -> Result<(), ClickError> {
    let graph: BTreeMap<_, _> = definitions
        .map(|definition| {
            let dependencies = definition
                .composite_body()
                .into_iter()
                .flat_map(CompositeResourceBody::contains)
                .filter_map(|resource| match resource {
                    ResourceClause::Conditional { resource, .. } => {
                        declared_composite_resource_name(resource).map(str::to_string)
                    }
                    ResourceClause::Named { resource, .. } => {
                        declared_composite_resource_name(resource).map(str::to_string)
                    }
                    ResourceClause::Declared {
                        kind: ResourceKind::Composite,
                        name,
                        ..
                    } => Some(name.clone()),
                    ResourceClause::ViewMemory(_)
                    | ResourceClause::OwnMemory(_)
                    | ResourceClause::MemoryAggregate { .. } => None,
                    ResourceClause::Declared { .. }
                    | ResourceClause::Quantified { .. }
                    | ResourceClause::Iterated(_) => None,
                })
                .filter(|dependency| {
                    dependency != definition.name()
                        || definition
                            .composite_body()
                            .is_none_or(|body| !body.has_conditional_body())
                })
                // A matched arm's children are containment too, and a child
                // may name another definition. The arm itself is the guard
                // that makes direct recursion finite, so only a cycle through
                // another definition is reported here.
                .chain(
                    definition
                        .composite_body()
                        .and_then(|body| body.matched.as_ref())
                        .into_iter()
                        .flat_map(|matched| &matched.arms)
                        .flat_map(|arm| &arm.body.contains)
                        .filter_map(|resource| {
                            declared_composite_resource_name(resource).map(str::to_string)
                        })
                        .filter(|dependency| dependency != definition.name()),
                )
                .collect::<Vec<_>>();
            (definition.name().to_string(), dependencies)
        })
        .collect();
    let mut permanent = BTreeSet::new();
    let mut visiting = Vec::new();
    for name in graph.keys() {
        reject_composite_resource_cycles_from(name, &graph, &mut permanent, &mut visiting)?;
    }
    Ok(())
}

fn reject_composite_resource_cycles_from(
    name: &str,
    graph: &BTreeMap<String, Vec<String>>,
    permanent: &mut BTreeSet<String>,
    visiting: &mut Vec<String>,
) -> Result<(), ClickError> {
    if permanent.contains(name) {
        return Ok(());
    }
    if let Some(index) = visiting.iter().position(|candidate| candidate == name) {
        let mut cycle = visiting[index..].to_vec();
        cycle.push(name.to_string());
        return Err(ClickError::new(format!(
            "composite resource cycle: {}",
            cycle.join(" -> ")
        )));
    }
    visiting.push(name.to_string());
    for dependency in graph.get(name).into_iter().flatten() {
        if graph.contains_key(dependency) {
            reject_composite_resource_cycles_from(dependency, graph, permanent, visiting)?;
        }
    }
    visiting.pop();
    permanent.insert(name.to_string());
    Ok(())
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/validation/definition_validation.rs");
}

#[cfg(test)]
mod read_authority_tests {
    use super::*;
    use crate::kernel::test_terms as t;
    use crate::surface::parser;
    use crate::surface::tests::raw_root_comparison;

    fn segment(
        state: ContractSegmentState,
        base: ProgramExpression,
        start: ProgramExpression,
        end: ProgramExpression,
    ) -> ContractSegment {
        ContractSegment {
            element_type: None,
            uninitialized: false,
            state,
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(base.clone()),
                start: SyntaxTerm::ProgramExpression(start.clone()),
                end: SyntaxTerm::ProgramExpression(end.clone()),
            },
            base,
            start,
            end,
        }
    }

    /// `Box<T>` owns `*self` and `T(*self)`. The argument reads the whole object
    /// the box owns, which is empty for a zero-sized `T`: nothing proves
    /// `0 < sizeof(T)`.
    #[test]
    fn an_owned_object_of_a_type_parameter_covers_a_clauses_read_of_it() {
        let source = "verifying \"boxes.rs\"; \
             fn keep<T>(b: Box<T>) -> Box<T> { consumes Box<T>(b); produces Box<T>(result); }";
        let layouts = parser::ProgramLayouts {
            language: Some(crate::languages::SourceLanguage::Rust),
            ..Default::default()
        };
        let file = parser::parse_with_layouts_and_aggregate_objects(source, layouts).unwrap();
        validate_click_definitions(&file).expect("the library's own resource is valid");
    }

    fn read(base: ProgramExpression, index: ProgramExpression) -> ResourceFactRead {
        ResourceFactRead {
            index,
            written_index: "i".to_owned(),
            expression: "read".to_owned(),
            ..ResourceFactRead::unindexed(base)
        }
    }

    fn analysis(
        read: &ResourceFactRead,
        contained: &[ResourceClause],
        assumptions: &PureFactContext,
        values: &ProgramValueBindings,
    ) -> ResourceFactReadAuthorityAnalysis {
        analyze_resource_fact_read_authority(
            read,
            contained,
            assumptions,
            ContractEnvironment::new(values, &BTreeMap::new()),
            &crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()),
            SpecDefinitions::new(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(&[]),
            ),
        )
    }

    #[test]
    fn viewable_segment_keeps_its_checked_end_and_refuses_a_wide_index() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let capture = |ty| {
            let root = KernelTerm::fixture_call(KernelType::Program(ty), "view_end".into(), vec![]);
            let segment = segment(
                ContractSegmentState::Current,
                ProgramExpression::value(ProgramValue::pointer(Address::symbolic(Variable(
                    983_341,
                )))),
                ProgramExpression::value(int32(0)),
                ProgramExpression::value(ExecutionValue::Shared(root.clone())),
            );
            let exports = KernelTermExport::machine_export_count();
            let evaluated = evaluate_segment_bounds(
                &segment,
                &PureFactContext::new(),
                ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
                &ExecutionState::new(),
                1,
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            (evaluated, root)
        };
        let (segment, root) = capture(ProgramType::Int32);
        let segment = segment.unwrap();
        assert_eq!(segment.range.retained_bounds().1.root(), Some(&root));
        assert_eq!(segment.range.loadable_byte_count().root(), Some(&root));
        assert_eq!(
            capture(ProgramType::UInt64).0.unwrap_err(),
            "segment end did not evaluate to int32"
        );
    }

    #[test]
    fn segment_bound_validation_retains_the_checked_word_and_refuses_128_bits() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let capture = |ty| {
            let root =
                KernelTerm::fixture_call(KernelType::Program(ty), "segment_end".into(), vec![]);
            let expression = ProgramExpression::value(ExecutionValue::Shared(root.clone()));
            let exports = KernelTermExport::machine_export_count();
            let bound = captured_segment_bound(
                &expression,
                ContractEnvironment::new(&ProgramValueBindings::new(), &BTreeMap::new()),
                &state,
                SpecDefinitions::new(
                    &PredicateEnvironment::new(&[]),
                    &ClickFunctionEnvironment::new(&[]),
                ),
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            (bound, root)
        };
        let (bound, root) = capture(ProgramType::UInt64);
        assert_eq!(bound.unwrap().shared(), Some(&root));
        assert!(capture(ProgramType::UInt128).0.is_none());
    }

    #[test]
    fn a_pointer_read_needs_all_of_its_bytes_even_at_the_view_base() {
        let base = ProgramExpression::value(ProgramValue::typed_pointer(
            Address::symbolic(Variable(983_342)),
            ProgramType::UInt8.ptr(),
        ));
        let zero = ProgramExpression::value(int32(0));
        let mut access = read(base.clone(), zero.clone());
        let pointer = ProgramType::struct_type("node").ptr();
        access.extent = Some(crate::kernel::AccessExtent::of_type(pointer));
        for (end, covered) in [(4, false), (7, false), (8, true)] {
            let mut view = segment(
                ContractSegmentState::Current,
                base.clone(),
                zero.clone(),
                ProgramExpression::value(int32(end)),
            );
            view.element_type = Some(ProgramType::UInt8);
            let result = analysis(
                &access,
                &[ResourceClause::ViewMemory(view)],
                &PureFactContext::new(),
                &ProgramValueBindings::new(),
            );
            assert_eq!(result.covered, covered, "{end} bytes");
        }
    }

    #[test]
    fn current_view_covers_a_zero_valued_cell() {
        let base = ProgramExpression::Variable(("cell".to_string()).into());
        let clause = ResourceClause::ViewMemory(segment(
            ContractSegmentState::Current,
            base.clone(),
            ProgramExpression::value(int32(0)),
            ProgramExpression::value(int32(1)),
        ));
        let result = analysis(
            &read(base, ProgramExpression::value(int32(0))),
            &[clause],
            &PureFactContext::new(),
            &ProgramValueBindings::new(),
        );
        assert!(
            result.covered,
            "a view covers reads regardless of the cell value"
        );
    }

    #[test]
    fn current_view_accepts_a_symbolic_in_bounds_read() {
        let base = ProgramExpression::Variable(("cell".to_string()).into());
        let index = ProgramExpression::Variable(("index".to_string()).into());
        let bound = ProgramExpression::Variable(("bound".to_string()).into());
        let clause = ResourceClause::ViewMemory(segment(
            ContractSegmentState::Current,
            base.clone(),
            ProgramExpression::value(int32(0)),
            bound.clone(),
        ));
        let index_value = t::int32_var(Variable(12_001));
        let bound_value = t::int32_var(Variable(12_002));
        let assumptions = PureFactContext::new()
            .assume_proposition(Proposition::condition_is(
                raw_root_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual,
                    &t::int32_literal(0),
                    &index_value,
                ),
                true,
            ))
            .assume_proposition(Proposition::condition_is(
                raw_root_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    &index_value,
                    &bound_value,
                ),
                true,
            ));
        let values = ProgramValueBindings::from([
            ("index".to_string(), t::int32_value(index_value)),
            ("bound".to_string(), t::int32_value(bound_value)),
        ]);
        let result = analysis(&read(base, index), &[clause], &assumptions, &values);
        assert!(
            result.covered,
            "scalar bounds should establish view coverage"
        );
    }

    #[test]
    fn current_view_does_not_cover_its_neighbor() {
        let base = ProgramExpression::Variable(("cell".to_string()).into());
        let clause = ResourceClause::ViewMemory(segment(
            ContractSegmentState::Current,
            base.clone(),
            ProgramExpression::value(int32(0)),
            ProgramExpression::value(int32(1)),
        ));
        let result = analysis(
            &read(base, ProgramExpression::value(int32(1))),
            &[clause],
            &PureFactContext::new(),
            &ProgramValueBindings::new(),
        );
        assert!(!result.covered, "a neighboring cell is outside the view");
    }

    #[test]
    fn old_view_does_not_cover_a_current_resource_fact() {
        let base = ProgramExpression::Variable(("cell".to_string()).into());
        let clause = ResourceClause::ViewMemory(segment(
            ContractSegmentState::Old,
            base.clone(),
            ProgramExpression::value(int32(0)),
            ProgramExpression::value(int32(1)),
        ));
        let result = analysis(
            &read(base, ProgramExpression::value(int32(0))),
            &[clause],
            &PureFactContext::new(),
            &ProgramValueBindings::new(),
        );
        assert!(
            !result.covered,
            "old memory cannot supply current read authority"
        );
        assert!(
            result
                .notes
                .iter()
                .any(|note| note.contains("not a current-state viewed memory resource"))
        );
    }

    #[test]
    fn public_definition_validation_accepts_a_viewed_fact_read() {
        let file =
            parser::parse("resource viewed_cell(p: int32*) { views p[0..1]; fact p[0] == 0; }")
                .expect("the viewed resource definition should parse");
        validate_click_definitions(&file)
            .expect("current viewed memory should provide static read authority");
    }

    #[test]
    fn only_earlier_facts_can_supply_missing_bounds_for_a_read() {
        let resource = |facts: &str| {
            parser::parse(&format!(
                "resource bounded(p: int32*, q: int32*, n: int32) {{
                    views p[0..n];
                    views q[0..1];
                    fact 0 <= q[0];
                    {facts}
                }}"
            ))
        };
        resource("fact q[0] < n; fact p[q[0]] == 0;").expect("both bounds use the body memory");
        let error = resource("fact p[q[0]] == 0; fact q[0] < n;").unwrap_err();
        assert!(error.message().contains("current read authority"));
    }

    #[test]
    fn public_definition_validation_rejects_an_uncovered_viewed_fact_read() {
        let error =
            parser::parse("resource viewed_neighbor(p: int32*) { views p[0..1]; fact p[1] == 0; }")
                .expect_err("an uncovered viewed fact read must reach public validation");
        assert!(error.message().contains("current read authority"));
    }
}

#[cfg(test)]
mod contract_name_tests {
    use super::*;

    #[test]
    fn unknown_contract_names_are_refused_without_checking_a_proof() {
        for (clause, name) in [
            ("requires missing > 0; ensures result == 1;", "missing"),
            ("ensures result == one;", "one"),
            ("ensures forall (k: int32) { k == absent };", "absent"),
        ] {
            let source = format!("int32 f(int32 x) {{ {clause} }} by {{ close(); }}");
            let file = crate::surface::parser::parse_file_items_with_library(&source).unwrap();
            let error = validate_click_definitions(&file).unwrap_err();
            assert!(
                error.message().contains(&format!("unknown name `{name}`")),
                "{}",
                error.message()
            );
            assert!(!error.message().contains("tactic"), "{}", error.message());
            assert!(
                !error.message().contains("kernel lowering"),
                "{}",
                error.message()
            );
        }
    }

    #[test]
    fn a_resource_body_reads_only_names_its_declaration_binds() {
        let parse = |declaration: &str| {
            parser::parse(&format!(
                "spec enum tree {{ leaf, node(int32) }}\n\
                 abstract resource tok(k: int32);\n\
                 resource plain(q: int32*) {{ owns *q; }}\n\
                 resource cell(q: int32*) {{ field v: int32; owns *q; fact *q == v; }}\n\
                 {declaration}"
            ))
        };
        let iterated = |range: &str, guard: &str, base: &str| {
            format!(
                "resource r(g: int32*, b: int32*, m: int32) {{ owns g[0..m]; \
                 forall (k: int32) where 0 <= k and k < {range} {{ \
                 if g[k] == {guard} {{ owns {base}[k..k + 1]; }} }} }}"
            )
        };
        let body = |clauses: &str| format!("resource r(p: int32*) {{ {clauses} }}");
        for declaration in [
            // Memory, borrowed memory, a named child and an unnamed one.
            body("owns *n;"),
            body("owns p[0..n];"),
            body("owns p[0..program::n];"),
            body("views p[n..4];"),
            body("owns c: cell(n);"),
            body("field w: int32; owns c: cell(p + n); fact c.v == w;"),
            body("owns plain(n);"),
            body("views plain(n);"),
            // A token's argument and quantity, and an allocation's size.
            body("owns tok(n);"),
            body("owns n of tok(1);"),
            body("owns allocation(p, n as uint64);"),
            // The guard, a fact, a field equation and a witness's condition.
            body("if n != 0 { owns *p; }"),
            body("owns *p; fact *p == n;"),
            body("owns *p; fact viewable(n[0..1]);"),
            body("field w: int32; owns *p; fact w == n;"),
            body("let q: int32* where q == n; owns *q;"),
            // A binder ends with its own clause or arm, and the guard comes
            // before the witnesses.
            body("owns *p; fact (forall (n: int32) { n == n }) and n == 0;"),
            body("if n != 0 { let n: int32* where n == p; owns *n; }"),
            "resource r(p: int32*) { field m: tree; match m { \
             tree::leaf => { owns *p; fact *p == n; }, \
             tree::node(n) => { owns *p; fact *p == n; } } }"
                .to_owned(),
            // Iterated ownership, and an abstract resource's memory.
            iterated("n", "1", "b"),
            iterated("m", "n", "b"),
            iterated("m", "1", "n"),
            "abstract resource r(p: int32*) { field w: int32; owns p[0..n]; }".to_owned(),
        ] {
            let error = parse(&declaration).expect_err(&declaration);
            assert!(
                error.message().contains("unknown name `n` in `")
                    && error.message().contains("(resource `r` body)"),
                "{declaration}: {}",
                error.message()
            );
        }
        for declaration in [
            body("field n: int32; owns p[0..n]; fact n == 0;"),
            body("let n: int32* where n == p; owns *n;"),
            body("owns *p; fact forall (n: int32) { n == n };"),
            "resource r(p: int32*) { field m: tree; match m { \
             tree::leaf => { owns *p; }, \
             tree::node(n) => { owns *p; fact *p == n; } } }"
                .to_owned(),
            iterated("m", "1", "b"),
            // A program function's name is a constant.
            "contract void clears(int32* q) { owns *q; }\n\
             void n(int32* q) { owns *q; }\n\
             resource r(p: int32*) { owns *p; fact clears(&n); }"
                .to_owned(),
        ] {
            parse(&declaration)
                .unwrap_or_else(|error| panic!("{declaration}: {}", error.message()));
        }
    }

    #[test]
    fn a_resource_parameter_type_and_a_predicate_read_only_bound_names() {
        let cell = "resource cell(q: int32*) { field v: int32; owns *q; }\n";
        let error = |declaration: &str| {
            parser::parse(&format!("{cell}{declaration}"))
                .expect_err(declaration)
                .message()
                .to_owned()
        };
        let refused = error("resource r(p: int32*, t: cell(n)) { field w: int32; }");
        assert!(
            refused.contains("unknown name `n` in `t: cell(n)` (resource `r` parameter)"),
            "{refused}"
        );
        for body in ["x > n", "(forall (n: int32) { n == n }) and n == x"] {
            let refused = error(&format!("predicate q(x: int32) {{ {body} }}"));
            assert!(
                refused.contains("predicate `q` reads the C object `n` by name"),
                "{refused}"
            );
        }
        for declaration in [
            "resource r(p: int32*, t: cell(p)) { field w: int32; owns t; fact t.v == w; }",
            "predicate q(x: int32) { forall (n: int32) { n == x implies x == n } }",
            "contract void clears(int32* q) { owns *q; }\n\
             void n(int32* q) { owns *q; }\n\
             predicate q(x: int32) { clears(&n) and x > 0 }",
        ] {
            parser::parse(&format!("{cell}{declaration}"))
                .unwrap_or_else(|error| panic!("{declaration}: {}", error.message()));
        }
    }

    #[test]
    fn true_and_false_are_bool_literals_that_compare_only_with_bool_values() {
        for (clause, accepted) in [
            ("ensures result == true;", false),
            ("ensures result == false;", false),
            ("requires x; ensures result == x;", false),
            ("requires flag; ensures result == x;", true),
            ("requires flag == false; ensures result == x;", true),
            ("ensures result == 1 or flag != true;", true),
        ] {
            let source = format!("int32 f(int32 x, bool flag) {{ {clause} }} by {{ close(); }}");
            let file = crate::surface::parser::parse_file_items_with_library(&source).unwrap();
            let result = validate_click_definitions(&file);
            if accepted {
                result.unwrap_or_else(|error| panic!("{clause}: {}", error.message()));
            } else {
                let error = result.unwrap_err();
                assert!(
                    error.message().contains("not Bool"),
                    "{clause}: {}",
                    error.message()
                );
                assert!(
                    !error.message().contains("unknown name"),
                    "{}",
                    error.message()
                );
            }
        }
    }

    #[test]
    fn a_c_parameter_spelled_true_keeps_its_c_meaning() {
        let source = "int32 f(int32 true) { ensures result == true + 1; } by { close(); }";
        let file = crate::surface::parser::parse_file_items_with_library(source).unwrap();
        validate_click_definitions(&file).unwrap();
    }

    #[test]
    fn contract_names_respect_parameters_lets_and_quantifier_scope() {
        let file = crate::surface::parser::parse_file_items_with_library(
            r#"
int32 f(int32 x) {
    let saved = x;
    requires forall (k: int32) { k == k };
    ensures forall (x: int32) { saved == saved and x == x };
} by { close(); }
"#,
        )
        .unwrap();
        validate_click_definitions(&file).unwrap();
    }
}

#[cfg(test)]
mod resource_function_composition_tests {
    use super::*;

    #[test]
    fn nested_read_free_getters_inspect_the_definition_once() {
        let file =
            parser::parse_file_items("function identity(value: int32) -> int32 { value }").unwrap();
        let definitions = file
            .click_function_definitions()
            .iter()
            .map(|definition| (definition.name(), definition))
            .collect();
        for depth in [16, 64, 256] {
            let mut expression = SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0)));
            for _ in 0..depth {
                expression = SyntaxTerm::Call {
                    name: "identity".into(),
                    arguments: vec![expression].into(),
                };
            }
            let predicates = BTreeMap::new();
            let mut collector = ResourceReadCollector::new(&predicates, &definitions, "nested");
            let mut reads = Vec::new();
            collector.expression(&expression, &mut reads).unwrap();
            assert!(reads.is_empty());
            assert_eq!(
                collector.visited_functions.body_inspections, 1,
                "depth {depth} must inspect only the one definition"
            );
            assert!(collector.visited_functions.active.is_empty());
        }
    }
}
