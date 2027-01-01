use super::*;
use crate::surface::integer_inference::{
    is_bare_numeral, is_literal_expression, native_numeral_type,
};
use crate::surface::parser::algebraic_field_c_type_supported;
use crate::surface::scoped_names::Scope;

/// C values carry their nominal types directly. Keep separate bindings
/// only for generated or specification-only values outside that map.
#[derive(Default)]
struct AlgebraicVariables {
    interface_types: ScopedBinders<InterfaceType>,
    nominal_types: ScopedBinders<ClickType>,
    checking_observation: bool,
    // In an instantiated proof, a calculated T and a variable of T
    // both denote the rigid algebraic parameter. In a declaration
    // they are still lexical and available for substitution.
    rigid_parameters: bool,
    check_integer_observations: bool,
}

impl std::ops::Deref for AlgebraicVariables {
    type Target = BinderMap<InterfaceType>;
    fn deref(&self) -> &Self::Target {
        self.interface_types.names()
    }
}

impl AlgebraicVariables {
    fn function(signature: &FunctionSignature, include_result: bool) -> Self {
        let mut variables = Self::parameters(signature.parameters());
        for parameter in signature.parameters() {
            variables.bind(
                qualified_program_name(parameter.name()),
                parameter.click_type().clone(),
            );
        }
        if include_result && signature.return_type() != InterfaceType::Void {
            variables.bind("result", signature.return_click_type());
        }
        variables
    }

    /// Put program names in the same scope as scalar arithmetic so
    /// observing a qualified name and observing an offset of that name
    /// see the same type, even under a binder of the same spelling.
    fn program_type(&self, name: &str) -> Option<ClickType> {
        let key = qualified_program_name(name);
        self.nominal_types.get(&key).cloned().or_else(|| {
            self.interface_types
                .get(&key)
                .copied()
                .map(ClickType::Program)
        })
    }

    // A program enum already has its instantiated fields, including
    // pointers to other program datatypes. Keep that schema when looking
    // through a tuple. A logical application on its own cannot recover
    // the program type of the pointee.
    fn program_match_type(&self, term: &SyntaxTerm) -> Option<crate::kernel::AlgebraicType> {
        let ty = match term {
            SyntaxTerm::ProgramExpression(
                program @ (ProgramExpression::Variable(_) | ProgramExpression::TypedLoad { .. }),
            ) => infer_program_expression_type(program, self)?,
            SyntaxTerm::Binding(name) => *self.get(name)?,
            SyntaxTerm::ProgramBinding(name) => self.program_type(name)?.interface_type()?,
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => return self.program_match_type(inner),
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let projection = crate::surface::projections::Projection::of(arms)?;
                InterfaceType::from(projection.result_type(&self.program_match_type(scrutinee)?)?)
            }
            _ => return None,
        };
        let InterfaceType::Parameter(ty) = ty else {
            return None;
        };
        ty.is_enum().then(|| ty.algebraic_type())
    }

    // A definition can go unused. Check its integer observations now,
    // even when there is no explicit calculation or static query.
    fn definition(parameters: &[FunctionParameter]) -> Self {
        Self {
            check_integer_observations: true,
            ..Self::parameters(parameters)
        }
    }

    fn parameters(parameters: &[FunctionParameter]) -> Self {
        let mut variables = Self::default();
        for parameter in parameters {
            variables.bind(parameter.name(), parameter.click_type().clone());
        }
        variables
    }

    fn scope(&self) -> Scope {
        self.interface_types.scope()
    }

    fn end(&mut self, scope: Scope) {
        self.interface_types.end(scope);
        self.nominal_types.end(scope);
    }

    /// Keep a generic binding's logical type for inference, even without
    /// a C carrier. The interface map only names values with a carrier.
    fn bind(&mut self, name: impl Into<SurfaceBinder>, click_type: ClickType) {
        let name = name.into();
        match click_type.interface_type() {
            Some(interface_type) => self.interface_types.bind(&name, interface_type),
            None => self.interface_types.hide(&name),
        }
        if matches!(name, SurfaceBinder::Generated(_))
            || matches!(
                click_type,
                ClickType::Function { .. }
                    | ClickType::Integer
                    | ClickType::Parameter(_)
                    | ClickType::Algebraic(_)
            )
        {
            self.nominal_types.bind(name, click_type);
        } else {
            self.nominal_types.hide(name);
        }
    }

    fn insert(&mut self, name: impl Into<SurfaceBinder>, interface_type: InterfaceType) {
        self.bind(name, ClickType::Program(interface_type));
    }

    /// A cast can determine an expression's type while its operand still
    /// contains a misspelled binding. An unevaluated query must check those
    /// names here because it will never lower the operand to a value.
    fn check_observed_names(
        &self,
        expression: &SyntaxTerm,
        context: &str,
    ) -> Result<(), ClickError> {
        let mut names = BTreeSet::new();
        crate::surface::lowering::collect_contract_expression_referenced_names(
            expression, &mut names,
        );
        for name in names {
            crate::instrumentation::record_deterministic_work(1);
            if self.nominal_types.get(&name).is_none() && self.interface_types.get(&name).is_none()
            {
                return Err(ClickError::new(format!(
                    "unknown operand `{name}` in {context}"
                )));
            }
        }
        Ok(())
    }

    fn argument_type(
        &self,
        expression: &SyntaxTerm,
        functions: &BinderMap<ClickFunctionType>,
        context: &str,
    ) -> Result<Option<ClickType>, ClickError> {
        if let Some(id) = expression.generated_binder() {
            return Ok(self.nominal_types.get(&id).cloned().or_else(|| {
                self.interface_types
                    .get(&id)
                    .map(|ty| ClickType::Program(*ty))
            }));
        }

        if let Some(cast_type) = generics::explicit_cast_click_type(expression) {
            return Ok(Some(cast_type));
        }
        match expression {
            SyntaxTerm::MachineContext(ty, _) => {
                return Ok(Some(if self.rigid_parameters {
                    machine_context::rigid_type(*ty)
                } else {
                    machine_context::lexical_type(*ty)
                }));
            }
            SyntaxTerm::Lambda {
                parameters, result, ..
            } => return Ok(Some(lambdas::signature(parameters, result))),

            SyntaxTerm::Field {
                field_type: Some(InterfaceType::Pointer(interned!(InterfaceType::Struct(_)))),
                lowered,
                ..
            } => {
                if let Some(interface_type) = infer_program_expression_type(lowered, self) {
                    return Ok(Some(ClickType::Program(interface_type)));
                }
            }
            SyntaxTerm::Package { form, .. } => {
                return Ok(Some(ClickType::Algebraic(form.result())));
            }
            SyntaxTerm::TypeValue(_) | SyntaxTerm::TypeOf(_) => {
                return Ok(Some(ClickType::type_value()));
            }
            SyntaxTerm::AlgebraicVariable { algebraic_type, .. }
            | SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
                return Ok(Some(ClickType::Algebraic(algebraic_type.clone())));
            }
            // A resource's field, `before.items`, has its declared type.
            SyntaxTerm::ResourceField(access) if access.click_type.is_some() => {
                return Ok(access.click_type.clone());
            }
            SyntaxTerm::Call { name, arguments } => {
                if let Some(function) = functions.get(name) {
                    let result = if function.type_parameters.is_empty() {
                        function.return_type.clone()
                    } else {
                        let actual_types = arguments
                            .iter()
                            .zip(&function.parameters)
                            .map(|(argument, parameter)| {
                                integer_inference::infer(
                                    argument,
                                    integer_inference::Context::Argument(parameter.click_type()),
                                    &|term| self.argument_type(term, functions, context),
                                )
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        let substitution = generics::infer_type_substitution(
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
                        .map_err(ClickError::new)?;
                        generics::instantiate_click_type(&function.return_type, &substitution)
                            .map_err(ClickError::new)?
                    };
                    return Ok(Some(result));
                }
            }
            SyntaxTerm::ProgramBinding(name) => return Ok(self.program_type(name)),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => {
                if let Some(nominal) = self.nominal_types.get(name) {
                    return Ok(Some(nominal.clone()));
                }
                if let Some(application) =
                    self.interface_types.get(name).and_then(|interface_type| {
                        AlgebraicTypeApplication::of_enum_interface_type(*interface_type)
                    })
                {
                    return Ok(Some(ClickType::Algebraic(application)));
                }
            }
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => {
                return self.argument_type(inner, functions, context);
            }
            _ => {}
        }
        let mut names = BTreeSet::new();
        crate::surface::lowering::collect_contract_expression_referenced_names(
            expression, &mut names,
        );
        let integers = names
            .into_iter()
            .filter(|name| {
                crate::instrumentation::record_deterministic_work(1);
                self.nominal_types.get(name) == Some(&ClickType::Integer)
            })
            .collect();
        Ok(
            match infer_scoped_spec_value_type(
                expression, self, &integers, functions, context, false,
            )? {
                SpecValueType::Integer => Some(ClickType::Integer),
                SpecValueType::Scalar(ty) => ty.map(ClickType::Program),
                SpecValueType::Function(ty) => Some(ty),
                SpecValueType::Proposition => Some(ClickType::Proposition),
                SpecValueType::Algebraic(ty) => Some(ClickType::Algebraic(ty)),
                SpecValueType::Sequence(_) => None,
            },
        )
    }
}

pub(in crate::surface) fn resource_match_arm_scopes<'a, 'b>(
    definition: &'b ResourceDefinition,
    lookup: impl Fn(&str) -> Option<&'a AlgebraicTypeDefinition>,
    resources: impl Fn(&str) -> Option<&'b ResourceDefinition>,
) -> Result<Vec<(String, Vec<(String, ClickType)>, ResourceDefinition)>, ClickError> {
    let Some(matched) = definition
        .composite_body()
        .and_then(|body| body.matched.as_ref())
    else {
        return Ok(vec![]);
    };
    let Some(ClickType::Algebraic(application)) = definition
        .fields()
        .iter()
        .find(|field| field.name() == matched.field)
        .map(ResourceFieldDefinition::click_type)
    else {
        return Err(ClickError::new(
            "resource match requires an algebraic resource field",
        ));
    };
    let datatype = lookup(&application.name)
        .ok_or_else(|| ClickError::new("unknown resource match datatype"))?;
    let reserved = definition
        .parameters()
        .iter()
        .map(|p| p.name())
        .chain(definition.fields().iter().map(|f| f.name()))
        .collect::<BTreeSet<_>>();
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    let variants: BTreeMap<_, _> = datatype
        .variants()
        .iter()
        .map(|variant| (variant.name(), variant))
        .collect();
    for arm in &matched.arms {
        crate::instrumentation::record_deterministic_work(1);
        if arm.type_name != datatype.name() {
            return Err(ClickError::new(
                "resource match pattern names the wrong datatype",
            ));
        }
        if !seen.insert(arm.variant.as_str()) {
            return Err(ClickError::new("resource match repeats a constructor arm"));
        }
        let variant = variants
            .get(arm.variant.as_str())
            .ok_or_else(|| ClickError::new("unknown resource match constructor"))?;
        if arm.bindings.len() != variant.fields().len() {
            return Err(ClickError::new(
                "resource match constructor has the wrong number of bindings",
            ));
        }
        let mut parameters = definition.parameters.clone();
        let mut bindings = Vec::new();
        let mut substitution = BTreeMap::new();
        let mut names = BTreeSet::new();
        for (index, (name, field)) in arm.bindings.iter().zip(variant.fields()).enumerate() {
            if reserved.contains(name.as_str()) || !names.insert(name.as_str()) {
                return Err(ClickError::new(
                    "resource match binding duplicates or shadows a resource name",
                ));
            }
            let ty = instantiate_field_type(datatype, application, field)?;
            match &ty {
                ClickType::Resource => {
                    return Err(ClickError::new("Resource is not an algebraic field type"));
                }
                ClickType::Program(_) => parameters.push(FunctionParameter {
                    name: name.clone(),
                    click_type: ty.clone(),
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                }),
                ClickType::Algebraic(application) => {
                    substitution.insert(
                        name.clone(),
                        SyntaxTerm::AlgebraicVariable {
                            name: name.clone().into(),
                            algebraic_type: application.clone(),
                            binder_index: index,
                        },
                    );
                }
                ClickType::Proposition | ClickType::Function { .. } | ClickType::Parameter(_) => {
                    return Err(ClickError::new("unresolved resource match binding type"));
                }
                // Mathematical bindings are carried into the kernel as
                // checked Integer identities alongside the arm schema.  C
                // parameter lowering is handled separately below; keeping
                // this branch empty preserves the source binding's carrier
                // without pretending it is a machine value.
                ClickType::Integer => {}
            }
            bindings.push((name.clone(), ty));
        }
        let binding_indexes = bindings
            .iter()
            .enumerate()
            .map(|(index, (name, ty))| (name.as_str(), (index, ty)))
            .collect();
        let BodyChildren {
            children,
            contains: body_contains,
            facts: body_facts,
        } = resource_body_children(
            definition,
            &arm.body,
            &binding_indexes,
            &reserved,
            &names,
            &resources,
        )?;
        let mut referenced = BTreeSet::new();
        for fact in &arm.body.facts {
            collect_click_proposition_referenced_names(fact, &mut referenced);
        }
        for resource in &arm.body.contains {
            if let ResourceClause::OwnMemory(segment) = resource {
                referenced.extend(contract_segment_referenced_names(segment));
            }
        }
        for child in &children {
            for argument in &child.arguments {
                collect_contract_expression_referenced_names(argument, &mut referenced);
            }
        }
        if let Some(name) = referenced
            .iter()
            .find(|name| !reserved.contains(name.as_str()) && !names.contains(name.as_str()))
        {
            return Err(ClickError::new(format!(
                "unbound name `{name}` in resource match arm"
            )));
        }
        let mut body = arm.body.clone();
        body.children = children
            .into_iter()
            .map(|mut child| {
                child.arguments = child
                    .arguments
                    .iter()
                    .map(|argument| {
                        substitute_contract_expression(argument, &substitution)
                            .map_err(ClickError::new)
                    })
                    .collect::<Result<_, _>>()?;
                Ok(child)
            })
            .collect::<Result<_, ClickError>>()?;
        body.contains = body_contains;
        body.fields = definition.fields().to_vec();
        body.facts = body_facts
            .iter()
            .map(|fact| substitute_click_proposition(fact, &substitution).map_err(ClickError::new))
            .collect::<Result<_, _>>()?;
        result.push((
            arm.variant.clone(),
            bindings,
            ResourceDefinition {
                name: definition.name.clone(),
                resource_parameters: definition.resource_parameters.clone(),
                parameters,
                composite_body: Some(body),
                field_schema: definition.field_schema.clone(),
                authorized: definition.authorized,
                sealed: definition.sealed,
            },
        ));
    }
    if seen.len() != datatype.variants().len() {
        return Err(ClickError::new(
            "resource match must cover every constructor",
        ));
    }
    Ok(result)
}

/// One resource body split for lowering: its named children, the clauses it
/// keeps (owned memory and unnamed owned declared resources), and its facts
/// without the child field equations the children now carry.
pub(in crate::surface) struct BodyChildren {
    pub(in crate::surface) children: Vec<ResourceChildBody>,
    pub(in crate::surface) contains: Vec<ResourceClause>,
    pub(in crate::surface) facts: Vec<SyntaxProposition>,
}

/// Splits `body`, a match arm or the unmatched body of `definition`, into
/// its named children and the clauses it keeps.
///
/// A child's field is set by one body equation `child.f == v`, where `v` is
/// an immediate constructor binding of the arm (`constructor_bindings`) or a
/// field of the parent itself, of the child field's type. A scalar parent
/// field used in a child argument or an unnamed resource argument is spelled
/// as the C name the kernel binds it to (see `resource_body_program_expression`).
pub(in crate::surface) fn resource_body_children<'b>(
    definition: &ResourceDefinition,
    body: &CompositeResourceBody,
    constructor_bindings: &BTreeMap<&str, (usize, &ClickType)>,
    reserved: &BTreeSet<&str>,
    names: &BTreeSet<&str>,
    resources: &impl Fn(&str) -> Option<&'b ResourceDefinition>,
) -> Result<BodyChildren, ClickError> {
    let no_values = BTreeMap::new();
    let field_names = ContractSubstitutions::with_body_fields_as_program_names(&no_values);
    let spell_fields = |arguments: &[SyntaxTerm]| {
        arguments
            .iter()
            .map(|argument| substitute_contract_expression_in(argument, &field_names))
            .collect::<Result<Vec<_>, _>>()
            .map_err(ClickError::new)
    };
    let mut equations =
        BTreeMap::<(crate::kernel::InstanceRef, &str), Vec<(usize, &SyntaxTerm)>>::new();
    for (index, fact) in body.facts.iter().enumerate() {
        if let SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } = fact
        {
            for (access, value) in [(left, right), (right, left)] {
                if let SyntaxTerm::ResourceField(access) = access
                    && access.children.is_empty()
                {
                    equations
                        .entry((access.identity, access.field.as_str()))
                        .or_default()
                        .push((index, value));
                }
            }
        }
    }
    let mut children = Vec::new();
    let mut contains = Vec::new();
    let mut child_names = BTreeSet::new();
    let mut child_equations = BTreeSet::new();
    for resource in &body.contains {
        let (binding, name, arguments) = match resource {
            ResourceClause::OwnMemory(_) => {
                contains.push(resource.clone());
                continue;
            }
            ResourceClause::Quantified {
                resource: inner, ..
            } => {
                let ResourceClause::Declared {
                    access: ResourceAccessMode::Own,
                    name,
                    resource_type_arguments,
                    ..
                } = inner.as_ref()
                else {
                    return Err(ClickError::new(
                        "resource body quantities require owned declared resources",
                    ));
                };
                if !resource_type_arguments.is_empty()
                    || resources(name).is_some_and(|child| !child.fields().is_empty())
                {
                    return Err(ClickError::new(
                        "resource body quantities require field-free declared resources",
                    ));
                }
                contains.push(
                    crate::surface::verification::substitute_resource_clause_for_summary_in(
                        resource,
                        &field_names,
                    )
                    .map_err(ClickError::new)?,
                );
                continue;
            }
            ResourceClause::Declared {
                type_schema,
                resource_type_arguments,
                resource_arguments,
                access: ResourceAccessMode::Own,
                kind,
                name,
                arguments,
                parameter_types,
            } => {
                // `authority(R(..))` is the one owned clause whose argument is
                // a resource type. It sits beside named children like any
                // other owned resource; other resource type arguments are
                // still unsupported here.
                if !resource_type_arguments.is_empty() && name != "authority" {
                    return Err(ClickError::new(
                        "resource type arguments in owned resource bodies are not supported yet",
                    ));
                }
                if resources(name).is_some_and(|child| !child.fields().is_empty()) {
                    return Err(ClickError::new(format!(
                        "an owned `{name}` in a resource body needs a child name, because `{name}` has fields"
                    )));
                }
                contains.push(ResourceClause::Declared {
                    type_schema: type_schema.clone(),
                    resource_type_arguments: resource_type_arguments.clone(),
                    resource_arguments: resource_arguments.clone(),
                    access: ResourceAccessMode::Own,
                    kind: *kind,
                    name: name.clone(),
                    arguments: spell_fields(arguments)?,
                    parameter_types: parameter_types.clone(),
                });
                continue;
            }
            ResourceClause::Named { binding, resource } => {
                let ResourceClause::Declared {
                    name,
                    arguments,
                    type_schema: _,
                    resource_type_arguments,
                    resource_arguments,
                    ..
                } = resource.as_ref()
                else {
                    return Err(ClickError::new(
                        "child ownership requires a declared resource",
                    ));
                };
                if !resource_arguments.is_empty() || !resource_type_arguments.is_empty() {
                    return Err(ClickError::new(format!(
                        "owned child `{}` passes resource arguments; nested resource-argument child ownership is not supported yet",
                        binding.name
                    )));
                }
                (binding, name, arguments)
            }
            _ => {
                return Err(ClickError::new(
                    "resource body children require exclusive ownership of memory, a declared resource, or a named child",
                ));
            }
        };
        if !binding.children.is_empty() {
            return Err(ClickError::new(
                "a resource child is one declared resource, not a child path",
            ));
        }
        // A child may be the parent's own definition or another declared
        // resource. Its arguments and field equations are checked against
        // its own definition, so resolve that first.
        let child_definition = if name == definition.name() {
            definition
        } else {
            resources(name).ok_or_else(|| {
                ClickError::new(format!(
                    "child `{}` names unknown resource `{name}`",
                    binding.name
                ))
            })?
        };
        if child_definition.parameters().len() != arguments.len() {
            return Err(ClickError::new(format!(
                "child `{}` passes {} argument(s) to resource `{name}`, which takes {}",
                binding.name,
                arguments.len(),
                child_definition.parameters().len()
            )));
        }
        if child_definition.fields().is_empty() {
            return Err(ClickError::new(format!(
                "child `{}` requires a field-bearing resource; `{name}` has no fields",
                binding.name
            )));
        }
        let arguments = spell_fields(arguments)?;
        for argument in &arguments {
            // C expressions are read-only. The kernel checks their value,
            // ownership requirements, and path obligations when rewriting.
            if !matches!(argument, SyntaxTerm::Call { .. }) {
                resource_argument_to_program_expression(argument)?;
            }
            // Pure calls are type checked by the shared specification lowerer.
        }
        if reserved.contains(binding.name.as_str())
            || names.contains(binding.name.as_str())
            || !child_names.insert(binding.name.clone())
        {
            return Err(ClickError::new(
                "child name duplicates or shadows a resource binding",
            ));
        }
        let mut field_bindings = Vec::new();
        for field in child_definition.fields() {
            let candidates = equations
                .get(&(binding.instance()?.into(), field.name()))
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "child `{}` needs an equation for field `{}`",
                        binding.name,
                        field.name()
                    ))
                })?;
            let [(fact_index, value)] = candidates.as_slice() else {
                return Err(ClickError::new(format!(
                    "duplicate child field equation: `{child}.{field}` is equated more than once before the body says where it is kept; write `fact {child}.{field} == parent_field;` before any other fact that reads `{child}.{field}`",
                    child = binding.name,
                    field = field.name()
                )));
            };
            let source = match value {
                SyntaxTerm::ResourceField(access)
                    if access.identity == crate::kernel::InstanceRef::Body
                        && access.children.is_empty() =>
                {
                    let parent = definition
                        .fields()
                        .get(access.field_index)
                        .filter(|parent| parent.name() == access.field)
                        .ok_or_else(|| ClickError::new("unknown parent field"))?;
                    if parent.click_type() != field.click_type() {
                        return Err(ClickError::new(format!(
                            "child `{}` field `{}` is related to parent field `{}` of another type",
                            binding.name,
                            field.name(),
                            parent.name()
                        )));
                    }
                    crate::kernel::ResourceChildField::Parent(access.field_index)
                }
                SyntaxTerm::Binding(variable)
                | SyntaxTerm::ProgramBinding(variable)
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(variable),
                )) => {
                    let (index, _) = constructor_bindings
                        .get(variable.as_str())
                        .filter(|(_, ty)| *ty == field.click_type())
                        .ok_or_else(|| {
                            ClickError::new(
                                "child field requires a constructor binding or parent field of the same type",
                            )
                        })?;
                    crate::kernel::ResourceChildField::Constructor(*index)
                }
                _ => {
                    return Err(ClickError::new(
                        "child fields must be related to immediate constructor bindings or parent fields",
                    ));
                }
            };
            field_bindings.push(source);
            child_equations.insert(*fact_index);
        }
        children.push(ResourceChildBody {
            name: binding.name.clone(),
            resource: name.clone(),
            identity: binding.instance()?,
            arguments,
            field_bindings,
        });
    }
    let facts = body
        .facts
        .iter()
        .enumerate()
        .filter(|(index, _)| !child_equations.contains(index))
        .map(|(_, fact)| fact.clone())
        .collect();
    Ok(BodyChildren {
        children,
        contains,
        facts,
    })
}

/// The unmatched body of `definition` with its named children split out, as
/// `resource_match_arm_scopes` splits an arm. `None` when the body is matched
/// or declares no named child, so it lowers exactly as written.
pub(in crate::surface) fn resource_unmatched_body_scope<'b>(
    definition: &ResourceDefinition,
    resources: impl Fn(&str) -> Option<&'b ResourceDefinition>,
) -> Result<Option<ResourceDefinition>, ClickError> {
    let Some(body) = definition.composite_body() else {
        return Ok(None);
    };
    if body.matched.is_some()
        || !body
            .contains
            .iter()
            .any(|clause| matches!(clause, ResourceClause::Named { .. }))
    {
        return Ok(None);
    }
    let reserved = definition
        .parameters()
        .iter()
        .map(|p| p.name())
        .chain(definition.fields().iter().map(|f| f.name()))
        .collect::<BTreeSet<_>>();
    let BodyChildren {
        children,
        contains,
        facts,
    } = resource_body_children(
        definition,
        body,
        &BTreeMap::new(),
        &reserved,
        &BTreeSet::new(),
        &resources,
    )?;
    if let Some(child) = children
        .iter()
        .find(|child| child.resource == definition.name)
    {
        return Err(ClickError::new(format!(
            "child `{}` of `{}` has the resource's own family; only a matched arm may own a same-family child, which must be a proper submodel",
            child.name, definition.name
        )));
    }
    let mut body = body.clone();
    body.children = children;
    body.contains = contains;
    body.facts = facts;
    Ok(Some(ResourceDefinition {
        name: definition.name.clone(),
        resource_parameters: definition.resource_parameters.clone(),
        parameters: definition.parameters.clone(),
        composite_body: Some(body),
        field_schema: definition.field_schema.clone(),
        authorized: definition.authorized,
        sealed: definition.sealed,
    }))
}

pub(super) fn validate_algebraic_type_declarations(
    definitions: &[AlgebraicTypeDefinition],
) -> Result<crate::kernel::DatatypeDeclarations, ClickError> {
    crate::surface::datatype_declarations::compile(definitions).map_err(ClickError::new)
}

/// Checks each resource definition's field names, field types, witnesses,
/// parameter types and the names it reads, and the names each predicate reads.
/// Declaration expansion runs this before it resolves field schemas, so a
/// malformed field reports its own cause.
pub(super) fn validate_resource_fields(
    file: &ClickFile,
    algebraic_definitions: &[AlgebraicTypeDefinition],
    program_functions: impl Fn(&str) -> bool,
) -> Result<(), ClickError> {
    let definitions = algebraic_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    validate_resource_field_declarations(file, &definitions)?;
    for definition in file.resource_definitions() {
        crate::surface::enter_ambient_declaration(definition.name());
        let parameters = definition
            .parameters()
            .iter()
            .map(|parameter| parameter.name())
            .collect();
        // A resource parameter's type is written over the ordinary parameters.
        for parameter in definition.resource_parameters() {
            refuse_unbound_resource_name(
                crate::surface::lowering::resource_clause_referenced_names(parameter)
                    .unwrap_or_default(),
                &parameters,
                &program_functions,
                &|| describe_resource_clause(parameter),
                &format!("resource `{}` parameter", definition.name()),
            )?;
        }
        if let Some(body) = definition.composite_body() {
            validate_resource_body_names(definition.name(), body, &parameters, &program_functions)?;
        }
    }
    for definition in file.predicate_definitions() {
        crate::surface::enter_ambient_declaration(definition.name());
        let Some(body) = definition.body() else {
            continue;
        };
        let mut names = BTreeSet::new();
        crate::surface::lowering::collect_click_proposition_referenced_names(body, &mut names);
        for parameter in definition.parameters() {
            names.remove(parameter.name());
        }
        if let Some(name) = names
            .iter()
            .find(|name| !name.contains("::") && !program_functions(name))
        {
            return Err(crate::surface::pure_body_reads_c_object(
                "predicate",
                definition.name(),
                name,
            ));
        }
    }
    crate::surface::clear_ambient_proof_source();
    Ok(())
}

fn validate_resource_field_declarations(
    file: &ClickFile,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
) -> Result<(), ClickError> {
    for definition in file.resource_definitions() {
        let mut names = definition
            .parameters()
            .iter()
            .map(|p| p.name())
            .collect::<BTreeSet<_>>();
        for field in definition.fields() {
            if !names.insert(field.name()) {
                return Err(ClickError::new(format!(
                    "resource `{}` field `{}` duplicates a field or parameter name",
                    definition.name(),
                    field.name()
                )));
            }
            if let ClickType::Algebraic(application) = field.click_type() {
                validate_type_application(
                    application,
                    definitions,
                    &format!("resource `{}` field `{}`", definition.name(), field.name()),
                )?;
            }
        }
        let field_names = definition
            .fields()
            .iter()
            .map(|field| field.name())
            .collect::<BTreeSet<_>>();
        if let Some(body) = definition.composite_body() {
            for witness in body.witnesses() {
                if field_names.contains(witness.name()) {
                    return Err(ClickError::new(format!(
                        "resource `{}` witness `{}` shadows a field",
                        definition.name(),
                        witness.name()
                    )));
                }
            }
        }
        if let Some(parameter) = definition
            .parameters()
            .iter()
            .find(|parameter| matches!(parameter.click_type(), ClickType::Algebraic(_)))
        {
            return Err(ClickError::new(format!(
                "resource `{}` parameter `{}` uses an algebraic type; algebraic resource arguments are not supported yet",
                definition.name(),
                parameter.name()
            )));
        }
    }

    Ok(())
}

/// Refuses the first of `names` that is neither in `scope` nor a program
/// function's; `clause` describes where it is written, only when refused.
fn refuse_unbound_resource_name(
    names: BTreeSet<String>,
    scope: &BTreeSet<&str>,
    program_function: &impl Fn(&str) -> bool,
    clause: &dyn Fn() -> String,
    context: &str,
) -> Result<(), ClickError> {
    match names.into_iter().find(|name| {
        !scope.contains(name.as_str()) && !name.contains("::") && !program_function(name)
    }) {
        Some(name) => Err(ClickError::new(format!(
            "unknown name `{name}` in `{}` ({context})",
            clause()
        ))
        .with_kind(crate::surface::ClickErrorKind::Type)),
        None => Ok(()),
    }
}

/// Refuses a name in a resource body that the declaration does not bind: a
/// parameter, a field, a witness, a match arm's constructor binding or a
/// clause's own binder. A body means the same thing wherever it is folded, so
/// it cannot read a variable of the function that folds it. A program
/// function's name is a constant, which `Contract(&f)` may name. The work is
/// the body as written.
fn validate_resource_body_names(
    resource: &str,
    body: &CompositeResourceBody,
    outer: &BTreeSet<&str>,
    program_function: &impl Fn(&str) -> bool,
) -> Result<(), ClickError> {
    use crate::surface::diagnostics::describe_click_proposition;
    use crate::surface::lowering::{
        collect_click_proposition_referenced_names, contract_segment_referenced_names,
        describe_iterated_clause, resource_clause_referenced_names,
    };
    let context = format!("resource `{resource}` body");
    let refuse = |names, scope: &BTreeSet<&str>, clause: &dyn Fn() -> String| {
        refuse_unbound_resource_name(names, scope, program_function, clause, &context)
    };
    let proposition_names = |proposition: &SyntaxProposition| {
        let mut names = BTreeSet::new();
        collect_click_proposition_referenced_names(proposition, &mut names);
        names
    };
    let mut scope = outer.clone();
    scope.extend(body.fields.iter().map(|field| field.name()));
    if let Some(matched) = &body.matched {
        for arm in &matched.arms {
            let mut scope = scope.clone();
            scope.extend(arm.bindings.iter().map(String::as_str));
            validate_resource_body_names(resource, &arm.body, &scope, program_function)?;
        }
    }
    // The guard decides whether the witnesses exist, so it cannot name one.
    if let Some(condition) = &body.condition {
        refuse(proposition_names(condition), &scope, &|| {
            format!("if {}", describe_click_proposition(condition))
        })?;
    }
    scope.extend(body.witnesses.iter().map(|witness| witness.name()));
    for clause in &body.contains {
        if let ResourceClause::Iterated(iterated) = clause {
            let mut names = proposition_names(&iterated.range);
            if let Some(guard) = &iterated.guard {
                names.extend(proposition_names(guard));
            }
            names.extend(contract_segment_referenced_names(&iterated.element));
            if let Some(binder) = iterated.binder.written() {
                names.remove(binder);
            }
            refuse(names, &scope, &|| describe_iterated_clause(iterated))?;
        } else if let Some(names) = resource_clause_referenced_names(clause) {
            refuse(names, &scope, &|| describe_resource_clause(clause))?;
        }
    }
    for fact in &body.facts {
        refuse(proposition_names(fact), &scope, &|| {
            format!("fact {}", describe_click_proposition(fact))
        })?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_algebraic_type_uses(
    catalog: &bounds::Catalog,
    local: &ClickFile,
    library: &ClickFile,
    algebraic_definitions: &[AlgebraicTypeDefinition],
    datatypes: &crate::kernel::DatatypeDeclarations,
    predicate_types: &BTreeMap<&str, &PredicateDefinition>,
    resource_definition_map: &BTreeMap<&str, &ResourceDefinition>,
    click_functions: &mut BinderMap<ClickFunctionType>,
) -> Result<(), ClickError> {
    let predicates = library
        .predicate_definitions()
        .iter()
        .chain(local.predicate_definitions());
    let functions = library
        .click_function_definitions()
        .iter()
        .chain(local.click_function_definitions());
    let theorems = library
        .theorem_definitions()
        .iter()
        .chain(local.theorem_definitions());
    let definitions = algebraic_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();

    for table in local.bounds.instances.values() {
        for instance in table.values() {
            let ty = &instance.ty;
            match ty {
                ClickType::Algebraic(app) => {
                    validate_type_application(app, &definitions, "bound instance")?
                }
                ClickType::Integer => {}
                ClickType::Program(program) if program.to_kernel_type().is_model_value() => {}
                _ => {
                    return Err(ClickError::new(
                        "a bound instance requires a concrete value type",
                    ));
                }
            }
        }
    }

    for (kind, name, type_parameters, parameters) in predicates
        .clone()
        .map(|definition| {
            (
                "predicate",
                definition.name(),
                definition.type_parameters(),
                definition.parameters(),
            )
        })
        .chain(functions.clone().map(|definition| {
            (
                "function",
                definition.name(),
                definition.type_parameters(),
                definition.parameters(),
            )
        }))
        .chain(theorems.clone().map(|definition| {
            (
                "theorem",
                definition.name(),
                definition.type_parameters(),
                definition.parameters(),
            )
        }))
    {
        crate::surface::enter_ambient_declaration(name);
        generics::validate_type_parameter_list(kind, name, type_parameters)?;
        for parameter in parameters {
            if let ClickType::Algebraic(application) = parameter.click_type() {
                validate_type_application(
                    application,
                    &definitions,
                    &format!("{kind} `{name}` parameter `{}`", parameter.name()),
                )?;
            }
        }
    }
    for definition in functions.clone() {
        if let ClickType::Algebraic(application) = definition.return_type() {
            validate_type_application(
                application,
                &definitions,
                &format!("function `{}` result", definition.name()),
            )?;
        }
    }
    validate_resource_field_declarations(local, &definitions)?;

    let no_bounds = TypeBounds::new();
    for definition in predicates {
        let Some(body) = definition.body() else {
            continue;
        };
        let mut variables = AlgebraicVariables::definition(definition.parameters());
        AlgebraicValidator {
            catalog,
            datatypes,
            type_bounds: &definition.type_bounds,
            click_functions,
            predicates: predicate_types,
            definitions: &definitions,
            context: &format!("predicate `{}`", definition.name()),
        }
        .proposition(body, &mut variables)?;
        if !definition.type_parameters().is_empty() {
            let click_variables: BinderMap<ClickType> = definition
                .parameters()
                .iter()
                .map(|parameter| (parameter.name().to_string(), parameter.click_type().clone()))
                .collect();
            GenericValidator {
                datatypes,
                type_bounds: &definition.type_bounds,
                click_functions,
                definitions: &definitions,
                context: &format!("predicate `{}`", definition.name()),
            }
            .proposition(
                body,
                &mut ScopedTypes::new(click_variables),
                predicate_types,
            )?;
        }
    }
    for definition in functions {
        // A library primitive operation has no body to check; its
        // signature is its whole surface meaning.
        let Some(body) = definition.body() else {
            continue;
        };
        with_function_parameter_types(
            definition.parameters(),
            click_functions,
            |click_functions| {
                let mut variables = AlgebraicVariables::definition(definition.parameters());
                let body_type = AlgebraicValidator {
                    catalog,
                    datatypes,
                    type_bounds: &definition.type_bounds,
                    click_functions,
                    predicates: predicate_types,
                    definitions: &definitions,
                    context: &format!("function `{}`", definition.name()),
                }
                .expression_in(
                    body,
                    &mut variables,
                    definition.return_type() == &ClickType::Integer,
                )?;
                if matches!(
                    definition.return_type(),
                    ClickType::Program(_) | ClickType::Integer | ClickType::Proposition
                ) {
                    let click_variables: BinderMap<ClickType> = definition
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            (parameter.name().to_string(), parameter.click_type().clone())
                        })
                        .collect();
                    // An ambient C name has no type in the pure parameter scope.
                    // Diagnose that forbidden dependency before reporting an unknown
                    // result carrier, retaining the existing purity diagnostic.
                    let mut referenced = BTreeSet::new();
                    crate::surface::lowering::collect_contract_expression_referenced_names(
                        body,
                        &mut referenced,
                    );
                    if let Some(object) = referenced
                        .iter()
                        .find(|name| !click_variables.contains_key(*name))
                    {
                        return Err(crate::surface::pure_body_reads_c_object(
                            "pure function",
                            definition.name(),
                            object,
                        ));
                    }
                    if definition.return_type() != &ClickType::Proposition {
                        GenericValidator {
                            datatypes,
                            type_bounds: &definition.type_bounds,
                            click_functions,
                            definitions: &definitions,
                            context: &format!("function `{}`", definition.name()),
                        }
                        .return_value(
                            body,
                            definition.return_type(),
                            &mut ScopedTypes::new(click_variables),
                        )?;
                    }
                }
                match (definition.return_type(), body_type) {
                    (ClickType::Proposition, _) => {
                        let types = ScopedTypes::new(
                            definition
                                .parameters()
                                .iter()
                                .map(|p| (p.name().to_string(), p.click_type().clone()))
                                .collect(),
                        );
                        let actual = infer_scoped_spec_value_type(
                            body,
                            &types.program_value_types,
                            &types.integers,
                            click_functions,
                            &format!("function `{}`", definition.name()),
                            false,
                        )?;
                        if actual != SpecValueType::Proposition {
                            return Err(ClickError::new(
                                "a Prop function must return a proposition",
                            ));
                        }
                    }
                    (ClickType::Function { .. }, _) => {
                        return Err(ClickError::new(
                            "function-valued declaration results are not supported yet",
                        ));
                    }
                    (ClickType::Resource, _) => {
                        return Err(ClickError::new(
                            "Resource function results are not supported",
                        ));
                    }
                    (ClickType::Parameter(_), _) => {}
                    (ClickType::Algebraic(expected), Some(actual)) if expected == &actual => {}
                    (ClickType::Algebraic(expected), Some(actual)) => {
                        return Err(ClickError::new(format!(
                            "function `{}` returns {}, but its body has type {}",
                            definition.name(),
                            describe_click_type(&ClickType::Algebraic(expected.clone())),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (ClickType::Algebraic(expected), None) => {
                        return Err(ClickError::new(format!(
                            "function `{}` returns {}, but its body is not algebraic",
                            definition.name(),
                            describe_click_type(&ClickType::Algebraic(expected.clone()))
                        )));
                    }
                    (ClickType::Program(_), Some(actual)) => {
                        return Err(ClickError::new(format!(
                            "function `{}` returns a C value, but its body has algebraic type {}",
                            definition.name(),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (ClickType::Program(_), None) => {}
                    (ClickType::Integer, None) => {}
                    (ClickType::Integer, Some(actual)) => {
                        return Err(ClickError::new(format!(
                            "function `{}` returns Integer, but its body has algebraic type {}",
                            definition.name(),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                }
                if !definition.type_parameters().is_empty() {
                    let click_variables: BinderMap<ClickType> = definition
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            (parameter.name().to_string(), parameter.click_type().clone())
                        })
                        .collect();
                    let actual = GenericValidator {
                        datatypes,
                        type_bounds: &definition.type_bounds,
                        click_functions,
                        definitions: &definitions,
                        context: &format!("function `{}`", definition.name()),
                    }
                    .expression(body, &mut ScopedTypes::new(click_variables))?;
                    if let Some(actual) = actual
                        && !generic_click_types_compatible(&actual, definition.return_type())
                    {
                        return Err(ClickError::new(format!(
                            "function `{}` returns {}, but its body has type {}",
                            definition.name(),
                            describe_click_type(definition.return_type()),
                            describe_click_type(&actual)
                        )));
                    }
                }
                Ok(())
            },
        )?;
    }
    for theorem in theorems {
        // Trusted index laws are stated over their admitted C formats. Validate
        // their signatures at those formats, just as theorem verification does.
        let formats = crate::surface::proof::kernel_law_index_types(theorem.name())
            .map(|(name, formats)| {
                formats
                    .into_iter()
                    .map(|format| Some((name, format)))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_else(|| vec![None]);
        with_function_parameter_types(theorem.parameters(), click_functions, |click_functions| {
            for index in formats {
                let mut variables = AlgebraicVariables::parameters(theorem.parameters());
                let mut click_variables = ScopedTypes::new(
                    theorem
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            (
                                parameter.name().to_string(),
                                match (index.as_ref(), parameter.click_type().clone()) {
                                    (Some((name, format)), ClickType::Parameter(parameter))
                                        if parameter == *name =>
                                    {
                                        ClickType::Program(*format)
                                    }
                                    (Some((name, format)), ClickType::Algebraic(application))
                                        if application.name == *name
                                            && application.arguments.is_empty() =>
                                    {
                                        ClickType::Program(*format)
                                    }
                                    (_, click_type) => click_type,
                                },
                            )
                        })
                        .collect(),
                );
                for requirement in theorem
                    .requires()
                    .iter()
                    .filter_map(Requirement::proposition)
                {
                    AlgebraicValidator {
                        catalog,
                        datatypes,
                        type_bounds: &theorem.type_bounds,
                        click_functions,
                        predicates: predicate_types,
                        definitions: &definitions,
                        context: &format!("theorem `{}` requirement", theorem.name()),
                    }
                    .proposition(requirement, &mut variables)?;
                    if !theorem.type_parameters().is_empty() {
                        GenericValidator {
                            datatypes,
                            type_bounds: &theorem.type_bounds,
                            click_functions,
                            definitions: &definitions,
                            context: &format!("theorem `{}` requirement", theorem.name()),
                        }
                        .proposition(
                            requirement,
                            &mut click_variables,
                            predicate_types,
                        )?;
                    }
                }
                for ensure in theorem.ensures() {
                    if let Ensure::Proposition(proposition) = ensure.ensure() {
                        AlgebraicValidator {
                            catalog,
                            datatypes,
                            type_bounds: &theorem.type_bounds,
                            click_functions,
                            predicates: predicate_types,
                            definitions: &definitions,
                            context: &format!("theorem `{}` ensure", theorem.name()),
                        }
                        .proposition(proposition, &mut variables)?;
                        if !theorem.type_parameters().is_empty() {
                            GenericValidator {
                                datatypes,
                                type_bounds: &theorem.type_bounds,
                                click_functions,
                                definitions: &definitions,
                                context: &format!("theorem `{}` ensure", theorem.name()),
                            }
                            .proposition(
                                proposition,
                                &mut click_variables,
                                predicate_types,
                            )?;
                        }
                    }
                }
            }
            Ok(())
        })?;
    }
    for definition in local.resource_definitions() {
        let type_bounds = local.bounds.resource_scope(definition.name());
        let Some(body) = definition.composite_body() else {
            continue;
        };
        let arm_scopes = resource_match_arm_scopes(
            definition,
            |name| definitions.get(name).copied(),
            |name| resource_definition_map.get(name).copied(),
        )?;
        for definition in std::iter::once(definition)
            .chain(arm_scopes.iter().map(|(_, _, definition)| definition))
        {
            let body = definition.composite_body().unwrap_or(body);
            let mut variables = AlgebraicVariables::parameters(definition.parameters());
            if let Some(condition) = body.condition() {
                AlgebraicValidator {
                    catalog,
                    datatypes,
                    type_bounds,
                    click_functions,
                    predicates: predicate_types,
                    definitions: &definitions,
                    context: &format!("resource `{}` condition", definition.name()),
                }
                .proposition(condition, &mut variables)?;
            }
            for fact in body.facts() {
                AlgebraicValidator {
                    catalog,
                    datatypes,
                    type_bounds,
                    click_functions,
                    predicates: predicate_types,
                    definitions: &definitions,
                    context: &format!("resource `{}` fact", definition.name()),
                }
                .proposition(fact, &mut variables)?;
            }
        }
    }
    for function in local.function_blocks().iter().chain(
        local
            .tactic_definitions()
            .iter()
            .map(|tactic| tactic.function_block()),
    ) {
        let mut requires_variables = AlgebraicVariables::function(function.signature(), false);
        let mut ensures_variables = AlgebraicVariables::function(function.signature(), true);
        for requirement in function
            .requires()
            .iter()
            .filter_map(Requirement::proposition)
        {
            AlgebraicValidator {
                catalog,
                datatypes,
                type_bounds: &no_bounds,
                click_functions,
                predicates: predicate_types,
                definitions: &definitions,
                context: &format!("requires clause in `{}`", function.signature().name()),
            }
            .proposition(requirement, &mut requires_variables)?;
        }
        for ensure in function.ensures() {
            if let Ensure::Proposition(proposition) = ensure.ensure() {
                AlgebraicValidator {
                    catalog,
                    datatypes,
                    type_bounds: &no_bounds,
                    click_functions,
                    predicates: predicate_types,
                    definitions: &definitions,
                    context: &format!("ensures clause in `{}`", function.signature().name()),
                }
                .proposition(proposition, &mut ensures_variables)?;
            }
        }
    }
    Ok(())
}

fn expression_is_integer_binding(expression: &SyntaxTerm, bindings: &BinderSet) -> bool {
    match expression {
        SyntaxTerm::Binding(name) => bindings.contains(name),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => bindings.contains(name),
        SyntaxTerm::Negate(inner) => expression_is_integer_binding(inner, bindings),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            expression_is_integer_binding(left, bindings)
                || expression_is_integer_binding(right, bindings)
        }
        _ => false,
    }
}

/// A definition pass has borrowed maps. Proofs already have indexed
/// environments. Borrow either directly without rebuilding a global map
/// for an individual operation.
pub(super) trait DeclarationMap<T> {
    fn selected(&self, name: &str) -> Option<&T>;
}
impl<T> DeclarationMap<T> for BTreeMap<&str, &T> {
    fn selected(&self, name: &str) -> Option<&T> {
        self.get(name).copied()
    }
}
impl<T> DeclarationMap<T> for BTreeMap<String, T> {
    fn selected(&self, name: &str) -> Option<&T> {
        self.get(name)
    }
}

/// A query in a proof may never pass through declaration validation. Check
/// its written operand with the same rules and only the names it mentions.
/// Unlike evaluation, this still inspects calls under nested type queries.
pub(in crate::surface) fn validate_query(
    operand: &SyntaxTerm,
    definitions: SpecDefinitions<'_>,
    binding: impl Fn(&SurfaceBinder) -> Option<ClickType>,
    program: impl Fn(&str) -> Option<ClickType>,
) -> Result<Option<ClickType>, String> {
    validate_operand(
        operand,
        OperandScope {
            catalog: &definitions.functions.bounds,
            datatypes: definitions.functions.datatypes()?,
            type_bounds: definitions.type_bounds,
            predicates: &definitions.predicates.definitions,
            definitions: definitions.functions.algebraic_type_definitions.as_ref(),
            rigid_parameters: true,
        },
        "`type_of`",
        binding,
        program,
        |name| {
            definitions
                .functions
                .get(name)
                .map(super::definition_validation::function_type)
        },
    )
}

/// The declarations needed to type-check an unevaluated expression. Read
/// only its free bindings and the signatures it actually calls.
pub(super) struct OperandScope<'a> {
    pub catalog: &'a bounds::Catalog,
    pub datatypes: &'a crate::kernel::DatatypeDeclarations,
    pub type_bounds: &'a TypeBounds,
    pub predicates: &'a dyn DeclarationMap<PredicateDefinition>,
    pub definitions: &'a dyn DeclarationMap<AlgebraicTypeDefinition>,
    pub rigid_parameters: bool,
}

pub(super) fn validate_operand(
    operand: &SyntaxTerm,
    scope: OperandScope<'_>,
    context: &str,
    binding: impl Fn(&SurfaceBinder) -> Option<ClickType>,
    program: impl Fn(&str) -> Option<ClickType>,
    function: impl Fn(&str) -> Option<ClickFunctionType>,
) -> Result<Option<ClickType>, String> {
    let mut variables = AlgebraicVariables::default();
    let mut names = BinderSet::new();
    crate::surface::lowering::collect_contract_expression_referenced_binders(operand, &mut names);
    let mut resolved = BinderMap::new();
    let mut functions = BinderMap::new();
    let mut arities = BTreeMap::new();
    let mut pending = vec![AnalysisInput::Term(operand)];
    while let Some(input) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if let AnalysisInput::Term(SyntaxTerm::ProgramBinding(name)) = input
            && let Some(ty) = program(name)
        {
            variables.bind(qualified_program_name(name), ty);
        }
        // Pre-resolved algebraic variables carry their own type even when
        // the theorem checker has no corresponding program binding.
        if let AnalysisInput::Term(SyntaxTerm::AlgebraicVariable {
            name,
            algebraic_type,
            ..
        }) = input
            && names.contains(name)
        {
            resolved.insert(name.clone(), algebraic_type);
        }
        if let AnalysisInput::Term(SyntaxTerm::Call { name, .. }) = input
            && functions.get(name).is_none()
            && let Some(signature) = function(name)
        {
            arities.insert(name.clone(), signature.parameters.len());
            functions.insert(name.clone(), signature);
        }
        input.for_each_child(|child| pending.push(child));
    }
    super::type_validation::validate_contract_expression_calls(operand, &arities, context)
        .map_err(|error| error.message().to_owned())?;
    for name in names {
        crate::instrumentation::record_deterministic_work(1);
        let ty = binding(&name)
            .or_else(|| variables.program_type(name.written()?))
            .or_else(|| {
                resolved
                    .get(&name)
                    .map(|ty| ClickType::Algebraic((*ty).clone()))
            })
            .ok_or_else(|| format!("unknown operand `{name}` in {context}"))?;
        variables.bind(name, ty);
    }
    // Free names have just been checked. Inner binders are accounted for
    // by the validator as it enters their scopes.
    variables.checking_observation = true;
    variables.rigid_parameters = scope.rigid_parameters;
    AlgebraicValidator {
        catalog: scope.catalog,
        datatypes: scope.datatypes,
        type_bounds: scope.type_bounds,
        click_functions: &functions,
        predicates: scope.predicates,
        definitions: scope.definitions,
        context,
    }
    .observed_operand(operand, &mut variables)
    .map_err(|error| error.message().to_owned())
}

struct AlgebraicValidator<'a> {
    catalog: &'a bounds::Catalog,
    datatypes: &'a crate::kernel::DatatypeDeclarations,
    type_bounds: &'a TypeBounds,
    click_functions: &'a BinderMap<ClickFunctionType>,
    predicates: &'a dyn DeclarationMap<PredicateDefinition>,
    definitions: &'a dyn DeclarationMap<AlgebraicTypeDefinition>,
    context: &'a str,
}

enum ArgumentOwner<'a> {
    Predicate(&'a str),
    Function(&'a str),
}

impl ArgumentOwner<'_> {
    fn check_argument(
        self,
        context: &str,
        argument: &SyntaxTerm,
        index: usize,
        expected: &ClickType,
        actual: Option<ClickType>,
    ) -> Result<(), ClickError> {
        let (kind, name, function) = match self {
            ArgumentOwner::Function(name) => ("function", name, true),
            ArgumentOwner::Predicate(name) => ("predicate", name, false),
        };
        match (expected, actual) {
            (ClickType::Function { .. }, _) if !function => {
                return Err(ClickError::new(
                    "specification function parameters and results are not supported yet",
                ));
            }
            (expected @ ClickType::Function { .. }, Some(actual)) if expected == &actual => {}
            (expected @ ClickType::Function { .. }, _) => {
                return Err(ClickError::new(format!(
                    "function `{name}` callback expects {}",
                    describe_click_type(expected)
                )));
            }
            (ClickType::Proposition, _) => {
                return Err(ClickError::new(
                    "specification function parameters and results are not supported yet",
                ));
            }
            (ClickType::Resource, _) => {
                return Err(ClickError::new(
                    "Resource is supported only as a theorem parameter",
                ));
            }
            (ClickType::Parameter(_), _) => {}
            (ClickType::Integer, Some(ClickType::Integer)) => {}
            (ClickType::Integer, _) if is_bare_numeral(argument) => {}
            (ClickType::Integer, _) => {
                return Err(ClickError::new(format!(
                    "{kind} `{name}` argument {index} expects Integer in {context}"
                )));
            }
            (ClickType::Algebraic(expected), Some(ClickType::Algebraic(actual)))
                if expected == &actual => {}
            (ClickType::Algebraic(expected), Some(ClickType::Algebraic(actual))) => {
                return Err(ClickError::new(format!(
                    "{kind} `{name}` argument {index} expects {}, got {} in {context}",
                    describe_click_type(&ClickType::Algebraic(expected.clone())),
                    describe_click_type(&ClickType::Algebraic(actual))
                )));
            }
            (ClickType::Algebraic(expected), _) => {
                return Err(ClickError::new(format!(
                    "{kind} `{name}` argument {index} expects {}, got a C value in {context}",
                    describe_click_type(&ClickType::Algebraic(expected.clone()))
                )));
            }
            (ClickType::Program(expected), actual) => {
                if function
                    && crate::surface::lowering::argument_is_null_pointer_constant(
                        argument, *expected,
                    )
                {
                    return Ok(());
                }
                if let Some(ClickType::Algebraic(actual)) = actual {
                    return Err(ClickError::new(format!(
                        "{kind} `{name}` argument {index} expects {}, got {} in {context}",
                        describe_interface_type(*expected),
                        describe_click_type(&ClickType::Algebraic(actual))
                    )));
                }
                match literal_fits(argument, *expected) {
                    Some(true) => return Ok(()),
                    Some(false) => {
                        return Err(ClickError::new(format!(
                            "{kind} `{name}` argument {index}: `{}` is not a value of {} in {context}; a conversion that can change the value is written, as in `({}) ...`",
                            crate::surface::diagnostics::describe_contract_expression(argument),
                            describe_interface_type(*expected),
                            describe_interface_type(*expected)
                        )));
                    }
                    None => {}
                }
                match actual {
                    Some(ClickType::Integer) => {
                        return Err(ClickError::new(format!(
                            "{kind} `{name}` argument {index} expects {}, got Integer in {context}",
                            describe_interface_type(*expected),
                        )));
                    }
                    Some(ClickType::Program(actual)) => {
                        let compatible = if function {
                            click_types_compatible(actual, *expected)
                        } else {
                            click_argument_types_compatible(actual, *expected)
                        };
                        if !compatible {
                            return Err(ClickError::new(format!(
                                "{kind} `{name}` argument {index} expects {}, got {} in {context}{}",
                                describe_interface_type(*expected),
                                describe_interface_type(actual),
                                written_conversion_hint(actual, *expected)
                            )));
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

impl AlgebraicValidator<'_> {
    fn proposition(
        &self,
        proposition: &SyntaxProposition,
        variables: &mut AlgebraicVariables,
    ) -> Result<(), ClickError> {
        for proposition in super::proposition_leaves(proposition) {
            self.proposition_one(proposition, variables)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn proposition_one(
        &self,
        proposition: &SyntaxProposition,
        variables: &mut AlgebraicVariables,
    ) -> Result<(), ClickError> {
        let context = self.context;
        match proposition {
            SyntaxProposition::Value(expression) => {
                self.expression(expression, variables)?;
                Ok(())
            }
            SyntaxProposition::Comparison { left, right, .. } => {
                let left_type = self.expression(left, variables)?;
                let right_type = self.expression(right, variables)?;
                // An algebraic value compares only with one of its own type:
                // never with a mathematical Integer or a C scalar.
                let other = match (&left_type, &right_type) {
                    (Some(algebraic), None) => Some((algebraic, right)),
                    (None, Some(algebraic)) => Some((algebraic, left)),
                    _ => None,
                };
                if let Some((algebraic, other)) = other {
                    let described =
                        match variables.argument_type(other, self.click_functions, context)? {
                            Some(ClickType::Integer) if !is_bare_numeral(other) => {
                                Some("Integer".to_string())
                            }
                            Some(ClickType::Program(actual)) => {
                                Some(describe_interface_type(actual))
                            }
                            _ if is_bare_numeral(other) => Some("an integer literal".to_string()),
                            _ => None,
                        };
                    if let Some(described) = described {
                        return Err(ClickError::new(format!(
                            "a comparison of algebraic {} with {described} in {context}: an algebraic value compares only with one of its own type",
                            describe_click_type(&ClickType::Algebraic(algebraic.clone()))
                        )));
                    }
                }
                Ok(())
            }
            SyntaxProposition::FloatClassification { expression, .. }
            | SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => self.expression(expression, variables).map(|_| ()),
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                let _ = (left, right);
                unreachable!("binary propositions are handled iteratively")
            }
            SyntaxProposition::Not(body)
            | SyntaxProposition::At {
                proposition: body, ..
            } => self.proposition(body, variables),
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
                if let ClickType::Algebraic(application) = interface_type {
                    return self.quantifier_body(name, application, body, variables);
                }
                if matches!(
                    interface_type,
                    ClickType::Function { .. } | ClickType::Parameter(_)
                ) {
                    return Err(ClickError::new(
                        "this quantifier binder type is not supported",
                    ));
                }
                let scope = variables.scope();
                match interface_type {
                    ClickType::Resource => {
                        return Err(ClickError::new("Resource quantifiers are not supported"));
                    }
                    ClickType::Program(_) => {
                        variables.bind(name, interface_type.clone());
                    }
                    ClickType::Integer => variables.bind(name, ClickType::Integer),
                    ClickType::Algebraic(_) => unreachable!("handled above"),
                    ClickType::Proposition
                    | ClickType::Function { .. }
                    | ClickType::Parameter(_) => {
                        unreachable!("refused above")
                    }
                }
                let result = self.proposition(body, variables);
                variables.end(scope);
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
                self.expression(start, variables)?;
                self.expression(end, variables)?;
                let bound = |bound| {
                    Ok::<_, ClickError>(
                        variables
                            .argument_type(bound, self.click_functions, context)?
                            .and_then(|ty| ty.interface_type()),
                    )
                };
                let item_type = integer_inference::range_item_type(bound(start)?, bound(end)?);
                let scope = variables.scope();
                variables.insert(item, item_type);
                let result = self.proposition(body, variables);
                variables.end(scope);
                result
            }
            SyntaxProposition::PredicateCall { name, arguments } => {
                let definition = self.predicates.selected(name.as_str());
                let actual_types = arguments
                    .iter()
                    .map(|argument| {
                        let algebraic = self.expression(argument, variables)?;
                        Ok(match algebraic {
                            Some(application) => Some(ClickType::Algebraic(application)),
                            None => {
                                variables.argument_type(argument, self.click_functions, context)?
                            }
                        })
                    })
                    .collect::<Result<Vec<_>, ClickError>>()?;
                let instantiated = definition
                    .filter(|definition| !definition.type_parameters().is_empty())
                    .map(|definition| {
                        let substitution = generics::infer_type_substitution(
                            "predicate",
                            definition.name(),
                            definition.type_parameters(),
                            definition
                                .parameters()
                                .iter()
                                .map(|parameter| parameter.click_type()),
                            arguments,
                            actual_types.clone(),
                        )
                        .map_err(ClickError::new)?;
                        generics::check_bounds(
                            &definition.type_bounds,
                            &substitution,
                            self.datatypes,
                            self.catalog,
                            self.type_bounds,
                        )
                        .map_err(ClickError::new)?;
                        generics::instantiate_predicate(definition, &substitution)
                            .map_err(ClickError::new)
                    })
                    .transpose()?;
                let definition = instantiated.as_ref().or(definition);
                for (index, actual) in actual_types.into_iter().enumerate() {
                    let Some(expected) =
                        definition.and_then(|definition| definition.parameters().get(index))
                    else {
                        continue;
                    };
                    ArgumentOwner::Predicate(name).check_argument(
                        self.context,
                        &arguments[index],
                        index,
                        expected.click_type(),
                        actual,
                    )?;
                }
                Ok(())
            }
            SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. } => Ok(()),
        }
    }

    #[inline(never)]
    fn quantifier_body(
        &self,
        name: &SurfaceBinder,
        application: &AlgebraicTypeApplication,
        body: &SyntaxProposition,
        variables: &mut AlgebraicVariables,
    ) -> Result<(), ClickError> {
        let scope = variables.scope();
        variables.bind(name, ClickType::Algebraic(application.clone()));
        let substitutions = BTreeMap::from([(
            name.to_string(),
            SyntaxTerm::AlgebraicVariable {
                name: name.to_string().into(),
                algebraic_type: application.clone(),
                binder_index: 0,
            },
        )]);
        let body = substitute_click_proposition(body, &substitutions).map_err(ClickError::new)?;
        let result = self.proposition(&body, variables);
        variables.end(scope);
        result
    }

    /// Preserve an Integer result carrier when an algebraic match is nested inside
    /// another algebraic match.  `AlgebraicValidator::expression` deliberately
    /// returns only algebraic result types, so a successful Integer match would
    /// otherwise fall through to the C scalar inference path at its parent.
    ///
    /// This is intentionally limited to the already validated match shape: every
    /// non-literal arm must be an Integer binding (or another Integer-valued
    /// nested match), while literal arms remain contextual and neutral.
    fn is_integer_match_result(
        &self,
        expression: &SyntaxTerm,
        variables: &mut AlgebraicVariables,
    ) -> Result<bool, ClickError> {
        match expression {
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.is_integer_match_result(inner, variables),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => Ok(self
                .is_integer_match_result(left, variables)?
                || self.is_integer_match_result(right, variables)?),
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let Some(algebraic_type) = self.expression(scrutinee, variables)? else {
                    return Ok(false);
                };
                let Some(definition) = self.definitions.selected(algebraic_type.name.as_str())
                else {
                    return Ok(false);
                };
                let variants: BTreeMap<_, _> = definition
                    .variants()
                    .iter()
                    .map(|variant| (variant.name(), variant))
                    .collect();
                crate::instrumentation::record_deterministic_work(variants.len());
                let program = variables.program_match_type(scrutinee);
                let mut has_integer_arm = false;
                for arm in arms {
                    crate::instrumentation::record_deterministic_work(1);
                    let Some(variant) = variants.get(arm.variant.as_str()) else {
                        return Ok(false);
                    };
                    let scope = variables.scope();
                    let mut algebraic_bindings = BTreeMap::new();
                    let mut integer_bindings = BinderSet::new();
                    for (binding_index, (binding, field)) in
                        arm.bindings.iter().zip(variant.fields()).enumerate()
                    {
                        let ty = match_field_type(
                            definition,
                            &algebraic_type,
                            field,
                            program.as_ref(),
                            &arm.variant,
                            binding_index,
                        )?;
                        variables.bind(binding, ty.clone());
                        match ty {
                            ClickType::Resource => {
                                return Err(ClickError::new(
                                    "Resource is not an algebraic field type",
                                ));
                            }
                            ClickType::Program(_) => {}
                            ClickType::Algebraic(algebraic_type) => {
                                algebraic_bindings.insert(
                                    binding.clone(),
                                    SyntaxTerm::AlgebraicVariable {
                                        name: binding.clone(),
                                        algebraic_type,
                                        binder_index: binding_index,
                                    },
                                );
                            }
                            ClickType::Integer => {
                                integer_bindings.insert(binding.clone());
                            }
                            ClickType::Proposition
                            | ClickType::Function { .. }
                            | ClickType::Parameter(_) => {}
                        }
                    }
                    let arm_body = substitute_contract_expression(&arm.body, &algebraic_bindings)
                        .map_err(ClickError::new)?;
                    let integer_arm = expression_is_integer_binding(&arm_body, &integer_bindings)
                        || self.is_integer_match_result(&arm_body, variables)?;
                    variables.end(scope);
                    if integer_arm {
                        has_integer_arm = true;
                    } else if !is_literal_expression(&arm_body) {
                        return Ok(false);
                    }
                }
                Ok(has_integer_arm)
            }
            _ => Ok(false),
        }
    }

    fn expression(
        &self,
        expression: &SyntaxTerm,
        variables: &mut AlgebraicVariables,
    ) -> Result<Option<AlgebraicTypeApplication>, ClickError> {
        self.expression_in(expression, variables, false)
    }

    fn expression_in(
        &self,
        mut expression: &SyntaxTerm,
        variables: &mut AlgebraicVariables,
        expected_integer: bool,
    ) -> Result<Option<AlgebraicTypeApplication>, ClickError> {
        let context = self.context;
        // A calculation itself has no algebraic sort. Check each leaf in
        // order without nesting a full expression validator per operator.
        if matches!(
            expression,
            SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
        ) {
            for part in integer_inference::calculation(expression, None) {
                if let integer_inference::Part::Operand(leaf) = part {
                    self.expression_in(leaf, variables, expected_integer)?;
                }
            }
            return Ok(None);
        }
        if variables.checking_observation && matches!(expression, SyntaxTerm::Let { .. }) {
            // A call inside a query can itself have a chain of aliases.
            // Use the same scoped binding pass as for a direct operand.
            return self
                .observed_operand(expression, variables)
                .map(|ty| match ty {
                    Some(ClickType::Algebraic(application)) => Some(application),
                    _ => None,
                });
        }
        // Keep the lexical type of Integer aliases for a query in a
        // subsequent initializer or the body. One scope and an iterative
        // chain keep deep generated aliases off the call stack.
        let mut aliases = None;
        loop {
            let SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Integer),
                value,
                body,
            } = expression
            else {
                let checked = self.expression_node(expression, variables, expected_integer);
                if let Some(scope) = aliases {
                    variables.end(scope);
                }
                return checked;
            };
            let value_type = self.expression_in(value, variables, true)?;
            if let Some(actual) = value_type {
                return Err(ClickError::new(format!(
                    "let binding `{name}` expects Integer, got {} in {context}",
                    describe_click_type(&ClickType::Algebraic(actual))
                )));
            }
            aliases.get_or_insert_with(|| variables.scope());
            variables.bind(name, ClickType::Integer);
            expression = body;
        }
    }

    fn observed_operand(
        &self,
        operand: &SyntaxTerm,
        variables: &mut AlgebraicVariables,
    ) -> Result<Option<ClickType>, ClickError> {
        // The reference walk accounts for lexical scopes. Nested packages
        // and queries have already had their names checked by the outer one.
        let nested = variables.checking_observation;
        if !nested {
            variables.check_observed_names(operand, self.context)?;
        }
        variables.checking_observation = true;
        let scope = variables.scope();
        let result = self.observed_expression(operand, variables);
        variables.end(scope);
        variables.checking_observation = nested;
        result
    }

    fn observed_expression(
        &self,
        mut operand: &SyntaxTerm,
        variables: &mut AlgebraicVariables,
    ) -> Result<Option<ClickType>, ClickError> {
        // Scope the values themselves instead of expanding let aliases. A
        // query may need a scalar or open parameter after the last binding.
        while let SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } = operand
        {
            let actual = self.observed_operand(value, variables)?;
            let Some(ty) = click_type.clone().or_else(|| actual.clone()) else {
                return Ok(None);
            };
            if let Some(actual) = actual
                && !generic_click_types_compatible(&actual, &ty)
                && !(is_literal_expression(value)
                    && matches!(ty, ClickType::Integer | ClickType::Program(_)))
            {
                return Err(ClickError::new(format!(
                    "let binding `{name}` expects {}, got {} in {}",
                    describe_click_type(&ty),
                    describe_click_type(&actual),
                    self.context
                )));
            }
            variables.bind(name, ty);
            operand = body;
        }
        if let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = operand {
            return self.match_result_type(scrutinee, arms, variables, false);
        }
        if let Some(ty) = self.expression(operand, variables)? {
            return Ok(Some(ClickType::Algebraic(ty)));
        }
        Ok(variables
            .argument_type(operand, self.click_functions, self.context)?
            .or_else(|| native_numeral_type(operand)))
    }

    /// Retain the whole result type for static observations. Callers
    /// checking only the algebraic sort can discard the scalar carrier.
    fn match_result_type(
        &self,
        scrutinee: &SyntaxTerm,
        arms: &[crate::surface::AlgebraicMatchArm],
        variables: &mut AlgebraicVariables,
        expected_integer: bool,
    ) -> Result<Option<ClickType>, ClickError> {
        let context = self.context;
        let Some(algebraic_type) = self.expression(scrutinee, variables)? else {
            return Err(ClickError::new(format!(
                "`match` scrutinee must be an algebraic datatype value in {context}"
            )));
        };
        let definition = self
            .definitions
            .selected(&algebraic_type.name)
            .ok_or_else(|| {
                ClickError::new(format!(
                    "unknown algebraic datatype `{}` in {context}",
                    algebraic_type.name
                ))
            })?;
        if definition.is_primitive() {
            return Err(ClickError::new(format!(
                "`match` needs a datatype; `{}` is a Click library primitive type with no constructors, in {context}",
                definition.name()
            )));
        }
        let program = variables.program_match_type(scrutinee);
        let mut seen = BTreeSet::new();
        let mut result_type: Option<ClickType> = None;
        for arm in arms {
            if arm.type_name != definition.name() {
                return Err(ClickError::new(format!(
                    "match for `{}` contains pattern for `{}` in {context}",
                    definition.name(),
                    arm.type_name
                )));
            }
            if !seen.insert(arm.variant.as_str()) {
                return Err(ClickError::new(format!(
                    "match for `{}` repeats variant `{}` in {context}",
                    definition.name(),
                    arm.variant
                )));
            }
            let variant = definition
                .variants()
                .iter()
                .find(|candidate| candidate.name() == arm.variant)
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "unknown variant `{}::{}` in {context}",
                        definition.name(),
                        arm.variant
                    ))
                })?;
            if arm.bindings.len() != variant.fields().len() {
                return Err(ClickError::new(format!(
                    "pattern `{}::{}` expects {} binding(s), got {} in {context}",
                    definition.name(),
                    arm.variant,
                    variant.fields().len(),
                    arm.bindings.len()
                )));
            }
            let scope = variables.scope();
            let mut algebraic_bindings = BTreeMap::new();
            let mut integer_bindings = BinderSet::new();
            let mut bindings = BTreeSet::new();
            for (binding_index, (binding, field)) in
                arm.bindings.iter().zip(variant.fields()).enumerate()
            {
                if !bindings.insert(binding) {
                    return Err(ClickError::new(format!(
                        "pattern `{}::{}` repeats binding `{binding}` in {context}",
                        definition.name(),
                        arm.variant
                    )));
                }
                match match_field_type(
                    definition,
                    &algebraic_type,
                    field,
                    program.as_ref(),
                    &arm.variant,
                    binding_index,
                )? {
                    ClickType::Resource => {
                        return Err(ClickError::new("Resource is not an algebraic field type"));
                    }
                    ClickType::Proposition | ClickType::Function { .. } => {
                        return Err(ClickError::new(
                            "specification function fields are not supported",
                        ));
                    }
                    field_type @ (ClickType::Parameter(_) | ClickType::Program(_)) => {
                        variables.bind(binding, field_type);
                    }
                    ClickType::Algebraic(algebraic_type) => {
                        variables.bind(binding, ClickType::Algebraic(algebraic_type.clone()));
                        algebraic_bindings.insert(
                            binding.clone(),
                            SyntaxTerm::AlgebraicVariable {
                                name: binding.clone(),
                                algebraic_type,
                                binder_index: binding_index,
                            },
                        );
                    }
                    ClickType::Integer => {
                        variables.bind(binding, ClickType::Integer);
                        integer_bindings.insert(binding.clone());
                    }
                }
            }
            let arm_body = substitute_contract_expression(&arm.body, &algebraic_bindings)
                .map_err(ClickError::new)?;
            let arm_type = if variables.checking_observation && !is_literal_expression(&arm_body) {
                self.observed_operand(&arm_body, variables)?
            } else {
                let algebraic_arm_type =
                    self.expression_in(&arm_body, variables, expected_integer)?;
                match algebraic_arm_type {
                    Some(application) => Some(ClickType::Algebraic(application)),
                    None => {
                        if expression_is_integer_binding(&arm_body, &integer_bindings)
                            || self.is_integer_match_result(&arm_body, variables)?
                        {
                            Some(ClickType::Integer)
                        } else if is_literal_expression(&arm_body) {
                            // Numeric syntax remains untyped until the
                            // surrounding match supplies its result carrier.
                            // Integer-returning functions perform that
                            // contextual check after this algebraic pass.
                            None
                        } else {
                            infer_contract_expression_type(
                                &arm_body,
                                variables,
                                self.click_functions,
                                context,
                            )?
                            .map(ClickType::Program)
                        }
                    }
                }
            };
            variables.end(scope);
            if let (Some(expected), Some(actual)) = (&result_type, &arm_type) {
                let compatible = match (expected, actual) {
                    // A match converts no arm. In particular a pointer
                    // cannot become a Boolean or change pointee type.
                    (ClickType::Program(expected), ClickType::Program(actual))
                        if expected.is_pointer() || actual.is_pointer() =>
                    {
                        expected == actual
                    }
                    (ClickType::Program(expected), ClickType::Program(actual)) => {
                        let integer = |ty: &InterfaceType| {
                            crate::kernel::MachineIntegerType::from_program_type(
                                ty.to_kernel_type(),
                            )
                        };
                        match (integer(expected), integer(actual)) {
                            (Some(expected), Some(actual)) => expected == actual,
                            _ => click_types_compatible(*actual, *expected),
                        }
                    }
                    _ => expected == actual,
                };
                if !compatible {
                    return Err(ClickError::new(format!(
                        "match for `{}` has incompatible arm result types {} and {} in {context}",
                        definition.name(),
                        describe_click_type(expected),
                        describe_click_type(actual)
                    )));
                }
            }
            if result_type.is_none() {
                result_type = arm_type;
            }
        }
        if let Some(ClickType::Program(ty)) = &result_type
            && ty.is_pointer()
            && arms.iter().any(|arm| {
                is_literal_expression(&arm.body)
                    && !crate::surface::lowering::argument_is_null_pointer_constant(&arm.body, *ty)
            })
        {
            return Err(ClickError::new(format!(
                "match for `{}` needs a pointer in every arm. Only a literal `0` can denote a null thin pointer in {context}",
                definition.name(),
            )));
        }
        let missing = definition
            .variants()
            .iter()
            .filter(|variant| !seen.contains(variant.name()))
            .map(|variant| variant.name())
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            return Err(ClickError::new(format!(
                "match for `{}` is not exhaustive; missing {} in {context}",
                definition.name(),
                missing.join(", ")
            )));
        }
        Ok(result_type)
    }

    fn expression_node(
        &self,
        expression: &SyntaxTerm,
        variables: &mut AlgebraicVariables,
        expected_integer: bool,
    ) -> Result<Option<AlgebraicTypeApplication>, ClickError> {
        let context = self.context;
        if let Some(reduced) = lambdas::reduce_head(expression).map_err(ClickError::new)? {
            if let SyntaxTerm::Let { value, .. } = expression {
                self.expression(value, variables)?;
            }
            return self.expression_in(&reduced, variables, expected_integer);
        }
        match expression {
            SyntaxTerm::MachineContext(ty, value) => {
                machine_context::check(*ty, value, |leaf| {
                    if let Some(algebraic) = self
                        .expression(leaf, variables)
                        .map_err(|error| error.message().to_owned())?
                    {
                        return Ok(Some(ClickType::Algebraic(algebraic)));
                    }
                    variables
                        .argument_type(leaf, self.click_functions, context)
                        .map_err(|error| error.message().to_owned())
                })
                .map_err(ClickError::new)?;
                Ok(None)
            }
            SyntaxTerm::IntegerContext(value) => {
                let previous = std::mem::replace(&mut variables.check_integer_observations, true);
                let result = self.expression_in(value, variables, true);
                variables.check_integer_observations = previous;
                result
            }

            SyntaxTerm::Proposition(proposition) => {
                self.proposition(proposition, variables)?;
                Ok(None)
            }
            SyntaxTerm::Resource(_) => Ok(None),
            SyntaxTerm::MethodCall { method, .. } => Err(ClickError::new(format!(
                "{context}: the method `{method}` was not resolved by its receiver's type"
            ))),
            SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionAllocation(_)
            | SyntaxTerm::RegionParameter { .. }
            | SyntaxTerm::RegionResource { .. } => Ok(None),
            SyntaxTerm::Lambda {
                parameters, body, ..
            } => {
                let scope = variables.scope();
                for (name, ty) in parameters {
                    variables.bind(name, ty.clone());
                }
                let checked = self.expression(body, variables);
                variables.end(scope);
                checked?;
                Ok(None)
            }
            SyntaxTerm::Apply {
                function,
                arguments,
            } => {
                let Some(ClickType::Function { .. }) =
                    variables.argument_type(function, self.click_functions, context)?
                else {
                    return Err(ClickError::new(
                        "application expects a specification lambda value",
                    ));
                };
                for argument in arguments {
                    self.expression(argument, variables)?;
                }
                Ok(None)
            }

            SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(_),
                operand,
            } => {
                // A pure Integer result has no C form. Leave the error
                // on the cast itself to the scalar checker, as before, while
                // still checking annotations in the call's arguments.
                if !variables.checking_observation
                    && let SyntaxTerm::Call { name, arguments } = operand.as_ref()
                    && self
                        .click_functions
                        .get(name)
                        .is_some_and(|function| function.return_type == ClickType::Integer)
                {
                    for argument in arguments {
                        self.expression(argument, variables)?;
                    }
                    return Ok(None);
                }
                // A cast fixes only its result. Its operand can contain
                // an independently annotated calculation, even outside a query.
                if self.expression(operand, variables)?.is_some() && variables.checking_observation
                {
                    return Err(ClickError::new(format!(
                        "cannot cast an algebraic value to a C type in {context}"
                    )));
                }
                Ok(None)
            }
            SyntaxTerm::Package { form, operand } => {
                use crate::surface::PackageForm;
                let actual = self.observed_operand(operand, variables)?.ok_or_else(|| {
                    ClickError::new(format!(
                        "cannot infer the package operand type in {context}"
                    ))
                })?;
                if !matches!(form, PackageForm::Pack)
                    && !matches!(&actual,ClickType::Algebraic(app) if app.name == "any")
                {
                    return Err(ClickError::new(format!(
                        "expected an any package in {context}"
                    )));
                }
                let target = match form {
                    PackageForm::Pack => Some(&actual),
                    PackageForm::Project(target) => Some(target.as_ref()),
                    PackageForm::Tag => None,
                };
                if let Some(target) = target {
                    generics::check_packable(target, self.datatypes, self.type_bounds)
                        .map_err(ClickError::new)?;
                }
                if let crate::surface::PackageForm::Project(target) = form
                    && let ClickType::Algebraic(app) = target.as_ref()
                    && !app.rigid
                {
                    validate_type_application(app, self.definitions, context)?;
                }
                Ok(Some(form.result()))
            }
            SyntaxTerm::TypeOf(operand) => {
                if self.observed_operand(operand, variables)?.is_none() {
                    return Err(ClickError::new(format!(
                        "cannot infer the operand type of `type_of` in {context}"
                    )));
                }
                Ok(Some(AlgebraicTypeApplication::concrete("type")))
            }
            SyntaxTerm::TypeValue(ty) => {
                match ty.as_ref() {
                    ClickType::Algebraic(app) if !app.rigid => {
                        validate_type_application(app, self.definitions, context)?;
                    }
                    ClickType::Resource | ClickType::Proposition | ClickType::Function { .. } => {
                        return Err(ClickError::new(format!(
                            "type quotation requires a value type in {context}"
                        )));
                    }
                    _ => {}
                }
                Ok(Some(AlgebraicTypeApplication::concrete("type")))
            }
            SyntaxTerm::IntegerLiteral(_) => Ok(None),
            SyntaxTerm::Negate(inner) => self.expression_in(inner, variables, expected_integer),
            SyntaxTerm::ResourceField(access) => Ok(match &access.click_type {
                Some(ClickType::Algebraic(ty)) => Some(ty.clone()),
                _ => None,
            }),
            SyntaxTerm::AlgebraicVariable { algebraic_type, .. } => {
                validate_type_application(algebraic_type, self.definitions, context)?;
                Ok(Some(algebraic_type.clone()))
            }
            SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments,
            } => {
                let definition = self
                    .definitions
                    .selected(algebraic_type.name.as_str())
                    .ok_or_else(|| {
                        ClickError::new(format!(
                            "unknown algebraic datatype `{}` in {context}",
                            algebraic_type.name
                        ))
                    })?;
                if algebraic_type.arguments.is_empty() && !definition.type_parameters().is_empty() {
                    return Err(ClickError::new(format!(
                        "{} in {context}",
                        super::unapplied_constructor_message(
                            definition.name(),
                            variant,
                            definition.type_parameters()
                        )
                    )));
                }
                if algebraic_type.arguments.len() != definition.type_parameters().len() {
                    return Err(ClickError::new(format!(
                        "algebraic datatype `{}` expects {} type argument(s), got {} in {context}",
                        definition.name(),
                        definition.type_parameters().len(),
                        algebraic_type.arguments.len()
                    )));
                }
                let variant_definition = definition
                    .variants()
                    .iter()
                    .find(|candidate| candidate.name() == variant)
                    .ok_or_else(|| {
                        ClickError::new(format!(
                            "unknown variant `{}::{variant}` in {context}",
                            definition.name()
                        ))
                    })?;
                if arguments.len() != variant_definition.fields().len() {
                    return Err(ClickError::new(format!(
                        "constructor `{}::{variant}` expects {} argument(s), got {} in {context}",
                        definition.name(),
                        variant_definition.fields().len(),
                        arguments.len()
                    )));
                }
                for (index, (argument, field)) in arguments
                    .iter()
                    .zip(variant_definition.fields())
                    .enumerate()
                {
                    let actual_algebraic = self.expression(argument, variables)?;
                    let expected = instantiate_field_type(definition, algebraic_type, field)?;
                    let field_type = &expected;
                    match (&expected, actual_algebraic) {
                        (ClickType::Proposition | ClickType::Function { .. }, _) => {
                            return Err(ClickError::new(
                                "specification function parameters and results are not supported yet",
                            ));
                        }
                        (ClickType::Resource, _) => {
                            return Err(ClickError::new(
                                "Resource is supported only as a theorem parameter",
                            ));
                        }
                        (ClickType::Parameter(_), _) => {}
                        (ClickType::Algebraic(expected), Some(actual)) if expected == &actual => {}
                        (ClickType::Algebraic(expected), Some(actual)) => {
                            return Err(ClickError::new(format!(
                                "constructor `{}::{variant}` argument {index} expects {}, got {} in {context}",
                                definition.name(),
                                describe_click_type(&ClickType::Algebraic(expected.clone())),
                                describe_click_type(&ClickType::Algebraic(actual))
                            )));
                        }
                        (ClickType::Algebraic(expected), None) => {
                            return Err(ClickError::new(format!(
                                "constructor `{}::{variant}` argument {index} expects {}, got a C value in {context}",
                                definition.name(),
                                describe_click_type(&ClickType::Algebraic(expected.clone()))
                            )));
                        }
                        (ClickType::Integer, None) => {}
                        (ClickType::Integer, Some(actual)) => {
                            return Err(ClickError::new(format!(
                                "constructor `{}::{variant}` argument {index} expects Integer, got algebraic {} in {context}",
                                definition.name(),
                                describe_click_type(&ClickType::Algebraic(actual))
                            )));
                        }
                        (ClickType::Program(expected), None)
                            if crate::surface::lowering::argument_is_null_pointer_constant(
                                argument, *expected,
                            ) => {}
                        (ClickType::Program(expected), Some(actual)) => {
                            return Err(ClickError::new(format!(
                                "constructor `{}::{variant}` argument {index} expects {}, got {} in {context}",
                                definition.name(),
                                describe_interface_type(*expected),
                                describe_click_type(&ClickType::Algebraic(actual))
                            )));
                        }
                        (ClickType::Program(expected), None) => {
                            // A C field takes a C value, not a mathematical
                            // Integer.
                            if !is_bare_numeral(argument)
                                && variables.argument_type(
                                    argument,
                                    self.click_functions,
                                    context,
                                )? == Some(ClickType::Integer)
                            {
                                return Err(ClickError::new(format!(
                                    "constructor `{}::{variant}` argument {index} expects {}, got Integer in {context}",
                                    definition.name(),
                                    describe_click_type(field_type),
                                )));
                            }
                            // An object pointer field takes a pointer to its own
                            // struct: the C types alone do not tell `struct node*`
                            // from another struct's pointer of the same layout.
                            if let Some(actual) = infer_contract_expression_type(
                                argument,
                                variables,
                                self.click_functions,
                                context,
                            )? && !(if actual.is_c_arithmetic() && expected.is_c_arithmetic() {
                                is_bare_numeral(argument) || implicitly_converts(actual, *expected)
                            } else {
                                click_types_compatible(actual, *expected)
                            }) {
                                let conversion = written_conversion_hint(actual, *expected);
                                return Err(ClickError::new(format!(
                                    "constructor `{}::{variant}` argument {index} expects {}, got {} in {context}{conversion}",
                                    definition.name(),
                                    describe_interface_type(*expected),
                                    describe_interface_type(actual)
                                )));
                            }
                        }
                    }
                }
                Ok(Some(algebraic_type.clone()))
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let result_type =
                    self.match_result_type(scrutinee, arms, variables, expected_integer)?;
                Ok(match result_type {
                    Some(ClickType::Algebraic(application)) => Some(application),
                    _ => None,
                })
            }
            SyntaxTerm::SequenceLiteral(elements) => {
                for element in elements {
                    self.expression(element, variables)?;
                }
                Ok(None)
            }
            SyntaxTerm::SequenceConcat(left, right)
            | SyntaxTerm::Add(left, right)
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
            | SyntaxTerm::Index(left, right) => {
                if variables.checking_observation && matches!(expression, SyntaxTerm::Index(..)) {
                    self.expression(left, variables)?;
                    let index = self.observed_operand(right, variables)?;
                    if !matches!(index, Some(ClickType::Integer))
                        && !matches!(index, Some(ClickType::Program(t)) if t.is_c_integer())
                    {
                        return Err(ClickError::new(format!(
                            "a subscript requires an integer index in {context}"
                        )));
                    }
                    return Ok(None);
                }
                self.expression(left, variables)?;
                self.expression(right, variables)?;
                Ok(None)
            }
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.expression_in(inner, variables, expected_integer),
            SyntaxTerm::BitwiseNot(inner) => {
                self.expression(inner, variables)?;
                Ok(None)
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                if variables.checking_observation {
                    // The result type of an if-expression comes from its
                    // branches. Validate the guard before erasing a query,
                    // including conversions nested inside comparisons.
                    let mut names = BinderSet::new();
                    collect_click_proposition_referenced_binders(condition, &mut names);
                    let integers = names
                        .into_iter()
                        .filter(|name| {
                            variables.nominal_types.get(name) == Some(&ClickType::Integer)
                        })
                        .collect();
                    super::type_validation::validate_scoped_proposition_expression_types(
                        condition,
                        variables,
                        &integers,
                        self.click_functions,
                        context,
                        true,
                    )?;
                }
                self.proposition(condition, variables)?;
                let then_type = self.expression_in(then_branch, variables, expected_integer)?;
                let else_type = self.expression_in(else_branch, variables, expected_integer)?;
                match (then_type, else_type) {
                    (None, None) => Ok(None),
                    (Some(then_type), Some(else_type)) if then_type == else_type => {
                        Ok(Some(then_type))
                    }
                    (Some(then_type), Some(else_type)) => Err(ClickError::new(format!(
                        "`if` has incompatible branch types {} and {} in {context}",
                        describe_click_type(&ClickType::Algebraic(then_type)),
                        describe_click_type(&ClickType::Algebraic(else_type))
                    ))),
                    (Some(_), None) | (None, Some(_)) => Err(ClickError::new(format!(
                        "`if` has one algebraic branch and one that is not in {context}"
                    ))),
                }
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                self.expression(start, variables)?;
                self.expression(end, variables)?;
                self.expression(initial, variables)?;
                // Read only captured names. The index and accumulator may
                // shadow an outer binding with a different type.
                let integers = lowering::contract_expression_referenced_bindings(expression)
                    .into_iter()
                    .filter(|name| variables.nominal_types.get(name) == Some(&ClickType::Integer))
                    .collect();
                let (accumulator_type, item_type) = infer_scoped_range_fold_bindings(
                    expression,
                    variables,
                    &integers,
                    self.click_functions,
                    context,
                    expected_integer,
                )?;
                let scope = variables.scope();
                let integer = accumulator_type == ClickType::Integer;
                variables.bind(accumulator, accumulator_type);
                variables.bind(item, item_type);
                let result = self.expression_in(body, variables, integer);
                variables.end(scope);
                result?;
                Ok(None)
            }
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let value_type = self.expression(value, variables)?;
                // Integer aliases are checked by the mathematical type validator.
                // This pass only checks embedded algebraic uses; substituting the
                // initializer would expand a linear chain of aliases exponentially.
                if matches!(click_type, Some(ClickType::Integer)) {
                    if let Some(actual) = value_type {
                        return Err(ClickError::new(format!(
                            "let binding `{name}` expects Integer, got {} in {context}",
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    return self.expression_in(body, variables, expected_integer);
                }
                match (click_type, &value_type) {
                    (Some(ClickType::Algebraic(expected)), Some(actual)) if expected == actual => {}
                    (Some(ClickType::Algebraic(expected)), Some(actual)) => {
                        return Err(ClickError::new(format!(
                            "let binding `{name}` expects {}, got {} in {context}",
                            describe_click_type(&ClickType::Algebraic(expected.clone())),
                            describe_click_type(&ClickType::Algebraic(actual.clone()))
                        )));
                    }
                    (Some(ClickType::Algebraic(expected)), None) => {
                        return Err(ClickError::new(format!(
                            "let binding `{name}` expects {}, got a C value in {context}",
                            describe_click_type(&ClickType::Algebraic(expected.clone()))
                        )));
                    }
                    (Some(ClickType::Program(expected)), Some(actual)) => {
                        return Err(ClickError::new(format!(
                            "let binding `{name}` expects {}, got {} in {context}",
                            describe_interface_type(*expected),
                            describe_click_type(&ClickType::Algebraic(actual.clone()))
                        )));
                    }
                    _ => {}
                }
                let substituted = substitute_contract_expression(
                    body,
                    &BTreeMap::from([(name.clone(), value.as_ref().clone())]),
                )
                .map_err(ClickError::new)?;
                self.expression_in(&substituted, variables, expected_integer)
            }
            SyntaxTerm::Call { name, arguments } if is_integer_truncation(name) => {
                let (left, right) =
                    integer_truncation_arguments(name, arguments).map_err(ClickError::new)?;
                for argument in [left, right] {
                    if self.expression(argument, variables)?.is_some() {
                        return Err(ClickError::new(format!(
                            "{name} expects mathematical Integer arguments in {context}"
                        )));
                    }
                }
                Ok(None)
            }
            SyntaxTerm::Call { name, arguments } if integer_conversion_target(name).is_some() => {
                let argument =
                    integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
                // Reverse conversions give their argument mathematical Integer
                // context. Do not infer a C width for a large contextual numeral;
                // the Integer validator and kernel check its type and range.
                if self.expression(argument, variables)?.is_some() {
                    return Err(ClickError::new(format!(
                        "{name} expects a mathematical Integer, not an algebraic value in {context}"
                    )));
                }
                Ok(None)
            }
            SyntaxTerm::Call { name, arguments } if name == "to_nat" => {
                let argument =
                    integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
                super::type_validation::validate_to_nat_argument_type(
                    argument,
                    variables,
                    self.click_functions,
                    context,
                )?;
                Ok(Some(AlgebraicTypeApplication::concrete("Nat")))
            }
            SyntaxTerm::Call { name, arguments } => {
                let function = self.click_functions.get(name);
                let actual_types = arguments
                .iter()
                .enumerate()
                .map(|(index, argument)| {
                    if function
                        .and_then(|function| function.parameters.get(index))
                        .is_some_and(|parameter| parameter.click_type() == &ClickType::Integer)
                    {
                        // An Integer parameter takes a mathematical Integer:
                        // neither an algebraic value nor a C value, which
                        // `to_integer(...)` converts.
                        if let Some(actual) = self.expression(
                            argument,
                            variables)? {
                            return Err(ClickError::new(format!(
                                "function `{name}` argument {index} expects Integer, got algebraic {} in {context}",
                                describe_click_type(&ClickType::Algebraic(actual))
                            )));
                        }
                        if !is_bare_numeral(argument)
                            && let Some(actual @ (ClickType::Program(_) | ClickType::Parameter(_))) =
                                variables.argument_type(argument, self.click_functions, context)?
                        {
                            return Err(ClickError::new(format!(
                                "function `{name}` argument {index} expects Integer, got {} in {context}; convert it with `to_integer(...)`",
                                describe_click_type(&actual)
                            )));
                        }
                        return Ok(Some(ClickType::Integer));
                    }
                    if function.and_then(|function| function.parameters.get(index))
                        .and_then(|p| integer_inference::deferred_numeral(p.click_type(), argument))
                        .is_some()
                    {
                        return Ok(None);
                    }
                    // An argument is at its parameter's type: arithmetic
                    // over values of a narrow one is that type's operator (G2).
                    if let Some(expected) = function
                        .and_then(|function| function.parameters.get(index))
                        .map(|parameter| parameter.click_type())
                        && narrow_arithmetic_value_type(
                            argument,
                            expected,
                            &format!("argument {index} of `{name}`"),
                            &mut |leaf| {
                                Ok(
                                    match variables.argument_type(leaf, self.click_functions, context)? {
                                        Some(ClickType::Program(interface_type)) => {
                                            SpecValueType::Scalar(Some(interface_type))
                                        }
                                        _ => SpecValueType::Scalar(None),
                                    },
                                )
                            },
                        )?
                        .is_some()
                    {
                        return Ok(Some(expected.clone()));
                    }
                    let algebraic = self.expression(
                        argument,
                        variables)?;
                    Ok(match algebraic {
                        Some(application) => Some(ClickType::Algebraic(application)),
                        None => variables.argument_type(argument, self.click_functions, context)?,
                    })
                })
                .collect::<Result<Vec<_>, ClickError>>()?;
                // A lexical parameter and its rigid proof identity need
                // the same evidence before observing them as integers.
                if (variables.check_integer_observations || variables.checking_observation)
                    && name == "to_integer"
                    && let [
                        Some(
                            ClickType::Parameter(parameter)
                            | ClickType::Algebraic(AlgebraicTypeApplication {
                                rigid: true,
                                name: parameter,
                                ..
                            }),
                        ),
                    ] = actual_types.as_slice()
                    && !self
                        .type_bounds
                        .get(parameter)
                        .is_some_and(|set| set.contains("uintn") || set.contains("intn"))
                {
                    return Err(ClickError::new(format!(
                        "Integer context cannot observe an operand of type parameter `{parameter}`"
                    )));
                }
                let substitution = function
                    .filter(|function| !function.type_parameters.is_empty())
                    .map(|function| {
                        generics::infer_type_substitution(
                            "function",
                            name,
                            &function.type_parameters,
                            function
                                .parameters
                                .iter()
                                .map(|parameter| parameter.click_type()),
                            arguments,
                            actual_types.clone(),
                        )
                        .map_err(ClickError::new)
                    })
                    .transpose()?;
                if let (Some(function), Some(substitution)) = (function, substitution.as_ref()) {
                    generics::check_bounds(
                        &function.type_bounds,
                        substitution,
                        self.datatypes,
                        self.catalog,
                        self.type_bounds,
                    )
                    .map_err(ClickError::new)?;
                }
                for (index, actual) in actual_types.into_iter().enumerate() {
                    let Some(expected) =
                        function.and_then(|function| function.parameters.get(index))
                    else {
                        continue;
                    };
                    let expected = substitution
                        .as_ref()
                        .map(|substitution| {
                            generics::instantiate_click_type(expected.click_type(), substitution)
                                .map_err(ClickError::new)
                        })
                        .transpose()?
                        .unwrap_or_else(|| expected.click_type().clone());
                    ArgumentOwner::Function(name).check_argument(
                        self.context,
                        &arguments[index],
                        index,
                        &expected,
                        actual,
                    )?;
                }
                let return_type = function
                    .map(|function| {
                        substitution
                            .as_ref()
                            .map(|substitution| {
                                generics::instantiate_click_type(
                                    &function.return_type,
                                    substitution,
                                )
                                .map_err(ClickError::new)
                            })
                            .transpose()
                            .map(|instantiated| {
                                instantiated.unwrap_or_else(|| function.return_type.clone())
                            })
                    })
                    .transpose()?;
                Ok(return_type.and_then(|return_type| match return_type {
                    ClickType::Resource => None,
                    ClickType::Proposition
                    | ClickType::Function { .. }
                    | ClickType::Parameter(_) => None,
                    ClickType::Algebraic(application) => Some(application),
                    ClickType::Program(_) => None,
                    ClickType::Integer => None,
                }))
            }
            // A C name of a Rust enum's type holds that enum's value.
            SyntaxTerm::ProgramBinding(name) => Ok(variables
                .program_type(name)
                .and_then(|ty| ty.interface_type())
                .and_then(AlgebraicTypeApplication::of_enum_interface_type)),
            // A proof arm can bind a logical value with no program
            // carrier. Keep its type inside constructors just as when
            // the binding is itself the observed operand.
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => Ok(match variables.nominal_types.get(name) {
                Some(ClickType::Algebraic(ty)) => Some(ty.clone()),
                _ => variables.get(name).and_then(|interface_type| {
                    AlgebraicTypeApplication::of_enum_interface_type(*interface_type)
                }),
            }),
            SyntaxTerm::Field {
                field_type: Some(ty),
                ..
            } => Ok(AlgebraicTypeApplication::of_enum_interface_type(*ty)),
            // Expansion can spell that same read with a retained type.
            SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad { value_type, .. })
            | SyntaxTerm::CUnary {
                op: CUnaryOp::TypedLoad(crate::surface::TypedLoadShape { value_type, .. }),
                ..
            }
            | SyntaxTerm::MemoryLoad { value_type, .. } => Ok(
                AlgebraicTypeApplication::of_enum_interface_type(InterfaceType::from(*value_type)),
            ),
            // A projected pointer can refer to a program datatype.
            // Keep the instance when the read retains the pattern syntax.
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::Load,
            } => {
                self.expression(operand, variables)?;
                Ok(
                    crate::surface::lowering::contract_expression_as_program_expression(operand)
                        .and_then(|p| infer_program_expression_type(&p, variables))
                        .and_then(InterfaceType::pointee)
                        .and_then(AlgebraicTypeApplication::of_enum_interface_type),
                )
            }
            // So does a load through a reference to one, whether
            // named by a binding or projected from an enum.
            SyntaxTerm::ProgramExpression(program @ ProgramExpression::Load(pointer))
                if matches!(
                    pointer.as_ref(),
                    ProgramExpression::Variable(_)
                        | ProgramExpression::EnumField { .. }
                        | ProgramExpression::EnumProject { .. }
                ) =>
            {
                Ok(infer_program_expression_type(program, variables)
                    .and_then(AlgebraicTypeApplication::of_enum_interface_type))
            }
            SyntaxTerm::QualifiedC { .. }
            | SyntaxTerm::CUnary { .. }
            | SyntaxTerm::ProgramExpression(_)
            | SyntaxTerm::ArrayIndex { .. }
            | SyntaxTerm::Field { .. }
            | SyntaxTerm::ResourceCount(_)
            | SyntaxTerm::ResourceWildcard => Ok(None),
        }
    }
}

/// Whether one of two types is Integer and the other a C integer.
fn integer_with_program_integer(left: &ClickType, right: &ClickType) -> bool {
    let c_integer = |click_type: &ClickType| matches!(click_type, ClickType::Program(interface_type) if interface_type.is_c_integer());
    (*left == ClickType::Integer && c_integer(right))
        || (*right == ClickType::Integer && c_integer(left))
}

fn generic_click_types_compatible(actual: &ClickType, expected: &ClickType) -> bool {
    match (actual, expected) {
        (ClickType::Program(actual), ClickType::Program(expected)) => {
            click_types_compatible(*actual, *expected)
        }
        // A value read through `T*` has the program carrier of `T`; a written
        // `T` is the lexical parameter. Both are the declaration's one `T`.
        (
            ClickType::Program(InterfaceType::Parameter(element)),
            ClickType::Parameter(parameter),
        )
        | (
            ClickType::Parameter(parameter),
            ClickType::Program(InterfaceType::Parameter(element)),
        ) => element.is_type_parameter() && element.name() == parameter,
        _ => actual == expected,
    }
}

/// Lexical Click types for the return check and generic inference. Bindings
/// are updated and undone in place; branching and nested lets do not copy
/// unrelated parameters or outer locals. The C and `Integer` names are
/// indexes of the scoped types, kept in step.
struct ScopedTypes {
    values: ScopedBinders<ClickType>,
    program_value_types: BinderMap<InterfaceType>,
    integers: BinderSet,
}

impl ScopedTypes {
    fn new(values: BinderMap<ClickType>) -> Self {
        let mut types = Self {
            values: ScopedBinders::default(),
            program_value_types: BinderMap::new(),
            integers: BinderSet::new(),
        };
        for (name, value) in &values {
            Self::index(
                &mut types.program_value_types,
                &mut types.integers,
                name,
                Some(value),
            );
        }
        types.values = ScopedBinders::new(values);
        types
    }

    fn index(
        program_value_types: &mut BinderMap<InterfaceType>,
        integers: &mut BinderSet,
        name: &SurfaceBinder,
        value: Option<&ClickType>,
    ) {
        program_value_types.remove(name);
        integers.remove(name);
        if let Some(value) = value {
            if let Some(ty) = value.interface_type() {
                program_value_types.insert(name, ty);
            }
            if *value == ClickType::Integer {
                integers.insert(name);
            }
        }
    }

    fn scope(&self) -> Scope {
        self.values.scope()
    }

    fn get(&self, name: &(impl binders::BinderKey + ?Sized)) -> Option<&ClickType> {
        self.values.get(name)
    }

    /// Binds `name` to `value` until the open scope ends; `None` hides it.
    fn bind(&mut self, name: impl Into<SurfaceBinder>, value: Option<ClickType>) {
        let name = name.into();
        Self::index(
            &mut self.program_value_types,
            &mut self.integers,
            &name,
            value.as_ref(),
        );
        match value {
            Some(value) => self.values.bind(name, value),
            None => self.values.hide(name),
        }
    }

    fn end(&mut self, scope: Scope) {
        let (program_value_types, integers) = (&mut self.program_value_types, &mut self.integers);
        self.values.end_with(scope, |name, value| {
            Self::index(program_value_types, integers, name, value)
        });
    }
}

struct GenericValidator<'a> {
    datatypes: &'a crate::kernel::DatatypeDeclarations,
    type_bounds: &'a TypeBounds,
    click_functions: &'a BinderMap<ClickFunctionType>,
    definitions: &'a BTreeMap<&'a str, &'a AlgebraicTypeDefinition>,
    context: &'a str,
}

impl GenericValidator<'_> {
    /// Keep algebraic match bindings available to condition checking. The
    /// ordinary checker still checks C comparisons and their carrier rules.
    fn return_condition(
        &self,
        condition: &SyntaxProposition,
        types: &mut ScopedTypes,
    ) -> Result<(), ClickError> {
        let context = self.context;
        let mut pending = vec![condition];
        while let Some(condition) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match condition {
                SyntaxProposition::And(left, right)
                | SyntaxProposition::Or(left, right)
                | SyntaxProposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxProposition::Not(body) => pending.push(body),
                SyntaxProposition::Comparison { left, right, .. } => {
                    let mut algebraic = false;
                    for operand in [left, right] {
                        // Arithmetic and sequence syntax cannot produce an
                        // algebraic value. Leave those carrier checks to the
                        // ordinary validator, including sequence comparisons.
                        if !matches!(
                            operand,
                            SyntaxTerm::Binding(_)
                                | SyntaxTerm::Package { .. }
                                | SyntaxTerm::TypeValue(_)
                                | SyntaxTerm::TypeOf(_)
                                | SyntaxTerm::ProgramBinding(_)
                                | SyntaxTerm::AlgebraicVariable { .. }
                                | SyntaxTerm::AlgebraicConstructor { .. }
                                | SyntaxTerm::Call { .. }
                                | SyntaxTerm::AlgebraicMatch { .. }
                                | SyntaxTerm::If { .. }
                                | SyntaxTerm::Let { .. }
                                | SyntaxTerm::Apply { .. }
                                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(_))
                        ) {
                            continue;
                        }
                        algebraic |= matches!(
                            self.expression(operand, types)?,
                            Some(ClickType::Algebraic(_) | ClickType::Parameter(_))
                        );
                    }
                    if algebraic {
                        self.proposition(condition, types, &BTreeMap::new())?;
                    } else {
                        validate_theorem_proposition_expression_types(
                            condition,
                            &types.program_value_types,
                            &types.integers,
                            self.click_functions,
                            context,
                        )?;
                    }
                }
                _ => validate_theorem_proposition_expression_types(
                    condition,
                    &types.program_value_types,
                    &types.integers,
                    self.click_functions,
                    context,
                )?,
            }
        }
        Ok(())
    }

    /// Check every return leaf against the declared scalar result type. Expected
    /// types flow through branches so null and Integer numerals stay contextual.
    /// Bool retains its strict rule, rather than accepting an implicit truth test.
    fn return_value(
        &self,
        mut expression: &SyntaxTerm,
        expected: &ClickType,
        types: &mut ScopedTypes,
    ) -> Result<(), ClickError> {
        let context = self.context;
        let scope = types.scope();
        let checked = (|| {
            while let SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } = expression
            {
                crate::instrumentation::record_deterministic_work(1);
                let inferred = infer_scoped_spec_value_type(
                    value,
                    &types.program_value_types,
                    &types.integers,
                    self.click_functions,
                    context,
                    click_type == &Some(ClickType::Integer),
                )?;
                if matches!(inferred, SpecValueType::Function(_)) {
                    let reduced = crate::surface::lowering::substitute_contract_expression(
                        body,
                        &BTreeMap::from([(name.clone(), value.as_ref().clone())]),
                    )
                    .map_err(ClickError::new)?;
                    return self.return_value(&reduced, expected, types);
                }
                let value_type = match inferred {
                    SpecValueType::Scalar(Some(ty)) => Some(ClickType::Program(ty)),
                    SpecValueType::Integer => Some(ClickType::Integer),
                    SpecValueType::Algebraic(application) => {
                        Some(ClickType::Algebraic(application))
                    }
                    _ => self.expression(value, types)?,
                };
                if let Some(declared) = click_type {
                    let null = declared.interface_type().is_some_and(|ty| {
                        crate::surface::lowering::argument_is_null_pointer_constant(value, ty)
                    });
                    let compatible = value_type.as_ref().is_some_and(|actual| {
                        generic_click_types_compatible(actual, declared)
                            && (declared != &ClickType::Program(InterfaceType::Bool)
                                || actual == declared)
                    });
                    if !null && !compatible {
                        return Err(ClickError::new(format!(
                            "let binding `{name}` expects {}, got {} in {context}",
                            describe_click_type(declared),
                            value_type
                                .as_ref()
                                .map(describe_click_type)
                                .unwrap_or_else(|| "an unknown type".to_string())
                        )));
                    }
                }
                types.bind(name, click_type.clone().or(value_type));
                expression = body;
            }
            self.return_leaf(expression, expected, types)
        })();
        types.end(scope);
        checked
    }

    fn return_leaf(
        &self,
        expression: &SyntaxTerm,
        expected: &ClickType,
        types: &mut ScopedTypes,
    ) -> Result<(), ClickError> {
        let context = self.context;
        crate::instrumentation::record_deterministic_work(1);
        match expression {
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.return_condition(condition, types)?;
                self.return_value(then_branch, expected, types)?;
                self.return_value(else_branch, expected, types)
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let scrutinee_type = self.expression(scrutinee, types)?;
                for arm in arms {
                    let fields = match &scrutinee_type {
                        Some(ClickType::Algebraic(application)) => self
                            .definitions
                            .get(application.name.as_str())
                            .and_then(|definition| {
                                let variant = definition
                                    .variants()
                                    .iter()
                                    .find(|variant| variant.name() == arm.variant)?;
                                Some((*definition, application, variant.fields()))
                            }),
                        _ => None,
                    };
                    let scope = types.scope();
                    let mut algebraic_bindings = BTreeMap::new();
                    for (index, binding) in arm.bindings.iter().enumerate() {
                        let value = fields
                            .and_then(|(definition, application, fields)| {
                                Some((definition, application, fields.get(index)?))
                            })
                            .map(|(definition, application, field)| {
                                instantiate_field_type(definition, application, field)
                            })
                            .transpose()?;
                        if let Some(ClickType::Algebraic(algebraic_type)) = &value {
                            algebraic_bindings.insert(
                                binding.clone(),
                                SyntaxTerm::AlgebraicVariable {
                                    name: binding.clone(),
                                    algebraic_type: algebraic_type.clone(),
                                    binder_index: index,
                                },
                            );
                        }
                        types.bind(binding, value);
                    }
                    // The scalar condition checker has only C carriers. Keep
                    // constructor-bound algebraic values typed in the selected arm,
                    // as the algebraic validation pass does.
                    let arm_body = if algebraic_bindings.is_empty() {
                        std::borrow::Cow::Borrowed(&arm.body)
                    } else {
                        std::borrow::Cow::Owned(
                            substitute_contract_expression(&arm.body, &algebraic_bindings)
                                .map_err(ClickError::new)?,
                        )
                    };
                    let checked = self.return_value(&arm_body, expected, types);
                    types.end(scope);
                    checked?;
                }
                Ok(())
            }
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right)
                if expected == &ClickType::Integer =>
            {
                self.return_value(left, expected, types)?;
                self.return_value(right, expected, types)
            }
            SyntaxTerm::Negate(inner) if expected == &ClickType::Integer => {
                self.return_value(inner, expected, types)
            }
            SyntaxTerm::RangeFold {
                initial,
                accumulator,
                item,
                body,
                ..
            } => {
                let (accumulator_type, item_type) = infer_scoped_range_fold_bindings(
                    expression,
                    &types.program_value_types,
                    &types.integers,
                    self.click_functions,
                    context,
                    expected == &ClickType::Integer,
                )?;
                self.return_value(initial, &accumulator_type, types)?;
                let scope = types.scope();
                types.bind(accumulator, Some(accumulator_type.clone()));
                types.bind(item, Some(item_type));
                let checked = self.return_value(body, &accumulator_type, types);
                types.end(scope);
                checked?;
                if generic_click_types_compatible(&accumulator_type, expected)
                    && (expected != &ClickType::Program(InterfaceType::Bool)
                        || &accumulator_type == expected)
                {
                    Ok(())
                } else {
                    Err(ClickError::new(format!(
                        "{context} returns {}, but its range fold has type {}",
                        describe_click_type(expected),
                        describe_click_type(&accumulator_type)
                    )))
                }
            }
            value
                if expected.interface_type().is_some_and(|ty| {
                    crate::surface::lowering::argument_is_null_pointer_constant(value, ty)
                }) =>
            {
                Ok(())
            }
            value => {
                let actual = infer_scoped_spec_value_type(
                    value,
                    &types.program_value_types,
                    &types.integers,
                    self.click_functions,
                    context,
                    expected == &ClickType::Integer,
                )?;
                let compatible = match (&actual, expected) {
                    (SpecValueType::Integer, ClickType::Integer) => true,
                    (
                        SpecValueType::Scalar(Some(actual)),
                        ClickType::Program(InterfaceType::Bool),
                    ) => *actual == InterfaceType::Bool,
                    (SpecValueType::Scalar(Some(actual)), ClickType::Program(expected)) => {
                        click_types_compatible(*actual, *expected)
                    }
                    _ => false,
                };
                if compatible {
                    return Ok(());
                }
                // Arithmetic over values of a narrow result type is that type's
                // operator (G2).
                if narrow_arithmetic_value_type(
                    value,
                    expected,
                    &format!("the body of {context}"),
                    &mut |leaf| {
                        infer_scoped_spec_value_type(
                            leaf,
                            &types.program_value_types,
                            &types.integers,
                            self.click_functions,
                            context,
                            false,
                        )
                    },
                )?
                .is_some()
                {
                    return Ok(());
                }
                // Generic applications can have a concrete instantiated result
                // even though the C/Integer checker sees a type parameter.
                let actual_type = if actual == SpecValueType::Scalar(None) {
                    self.expression(value, types)?
                } else {
                    None
                };
                if let Some(actual_type) = &actual_type
                    && generic_click_types_compatible(actual_type, expected)
                    && (expected != &ClickType::Program(InterfaceType::Bool)
                        || actual_type == expected)
                {
                    return Ok(());
                }
                let actual_description = actual_type
                    .as_ref()
                    .map(describe_click_type)
                    .unwrap_or_else(|| describe_spec_value_type(&actual));
                if expected == &ClickType::Program(InterfaceType::Bool) {
                    if actual == SpecValueType::Scalar(None) {
                        return Err(ClickError::new(format!(
                            "{context} returns Bool, but its body can produce `{}`, whose type is not known to be Bool",
                            crate::surface::diagnostics::describe_contract_expression(value)
                        )));
                    }
                    return Err(ClickError::new(format!(
                        "{context} returns Bool, but its body can produce `{}` of type {}; a `Bool` body's values are `true`, `false`, comparisons and other `Bool` values",
                        crate::surface::diagnostics::describe_contract_expression(value),
                        actual_description
                    )));
                }
                Err(ClickError::new(format!(
                    "{context} returns {}, but its body can produce `{}` of type {}",
                    describe_click_type(expected),
                    crate::surface::diagnostics::describe_contract_expression(value),
                    actual_description
                )))
            }
        }
    }

    fn expression(
        &self,
        expression: &SyntaxTerm,
        variables: &mut ScopedTypes,
    ) -> Result<Option<ClickType>, ClickError> {
        let context = self.context;
        if let Some(id) = expression.generated_binder() {
            return Ok(variables.get(&id).cloned());
        }

        if let Some(reduced) = lambdas::reduce_head(expression).map_err(ClickError::new)? {
            if let SyntaxTerm::Let { value, .. } = expression {
                self.expression(value, variables)?;
            }
            return self.expression(&reduced, variables);
        }
        if let Some(cast_type) = generics::explicit_cast_click_type(expression) {
            if let SyntaxTerm::CUnary { operand, .. } = expression {
                self.expression(operand, variables)?;
            }
            return Ok(Some(cast_type));
        }
        match expression {
            SyntaxTerm::MachineContext(ty, value) => {
                machine_context::check(*ty, value, |leaf| {
                    self.expression(leaf, variables)
                        .map_err(|error| error.message().to_owned())
                })
                .map_err(ClickError::new)?;
                Ok(Some(machine_context::lexical_type(*ty)))
            }
            SyntaxTerm::IntegerContext(_) => Ok(Some(ClickType::Integer)),

            SyntaxTerm::Proposition(_) => {
                infer_scoped_spec_value_type(
                    expression,
                    &variables.program_value_types,
                    &variables.integers,
                    self.click_functions,
                    context,
                    false,
                )?;
                Ok(Some(ClickType::Proposition))
            }
            SyntaxTerm::Resource(_) => Ok(Some(ClickType::Resource)),
            SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionAllocation(_)
            | SyntaxTerm::RegionParameter { .. }
            | SyntaxTerm::RegionResource { .. }
            | SyntaxTerm::MethodCall { .. } => Ok(None),
            SyntaxTerm::Lambda {
                parameters,
                result,
                body,
            } => {
                let scope = variables.scope();
                for (name, ty) in parameters {
                    variables.bind(name, Some(ty.clone()));
                }
                let checked = self.return_value(body, result, variables);
                variables.end(scope);
                checked?;
                Ok(Some(lambdas::signature(parameters, result)))
            }
            SyntaxTerm::Apply {
                function,
                arguments,
            } => {
                let Some(ClickType::Function { parameters, result }) =
                    self.expression(function, variables)?
                else {
                    return Err(ClickError::new(
                        "application expects a specification lambda value",
                    ));
                };
                lambdas::check_arity(parameters.len(), arguments.len()).map_err(ClickError::new)?;
                for (expected, argument) in parameters.iter().zip(arguments) {
                    self.return_value(argument, expected, variables)?;
                }
                Ok(Some(*result))
            }

            SyntaxTerm::Package { form, operand } => {
                let actual = self.expression(operand, variables)?;
                if matches!(form, crate::surface::PackageForm::Pack)
                    && let Some(ty) = &actual
                {
                    generics::check_packable(ty, self.datatypes, self.type_bounds)
                        .map_err(ClickError::new)?;
                }
                if !matches!(form, crate::surface::PackageForm::Pack)
                    && let Some(actual) = actual
                    && actual != ClickType::Algebraic(AlgebraicTypeApplication::concrete("any"))
                {
                    return Err(ClickError::new(format!(
                        "expected an any package in {context}"
                    )));
                }
                Ok(Some(ClickType::Algebraic(form.result())))
            }
            SyntaxTerm::TypeOf(operand) => {
                self.expression(operand, variables)?;
                Ok(Some(ClickType::type_value()))
            }
            SyntaxTerm::TypeValue(_) => Ok(Some(ClickType::type_value())),
            SyntaxTerm::Negate(_) if is_bare_numeral(expression) => {
                Ok(native_numeral_type(expression))
            }
            term @ SyntaxTerm::IntegerLiteral(_) => Ok(native_numeral_type(term)),
            SyntaxTerm::Negate(inner) => Ok(match self.expression(inner, variables)? {
                Some(ClickType::Program(ty)) => {
                    arithmetic_result_type(Some(ty), Some(ty)).map(ClickType::Program)
                }
                other => other,
            }),
            SyntaxTerm::ResourceField(access) => Ok(access.click_type.clone()),
            SyntaxTerm::AlgebraicVariable { algebraic_type, .. } => {
                Ok(Some(ClickType::Algebraic(algebraic_type.clone())))
            }
            SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments,
            } => {
                let definition = self.definitions[algebraic_type.name.as_str()];
                let variant = definition
                    .variants()
                    .iter()
                    .find(|candidate| candidate.name() == variant)
                    .expect("constructors were validated before generic inference");
                for (index, (argument, field)) in arguments.iter().zip(variant.fields()).enumerate()
                {
                    let expected = instantiate_field_type(definition, algebraic_type, field)?;
                    if let Some(expected) = expected.interface_type()
                        && crate::surface::lowering::argument_is_null_pointer_constant(
                            argument, expected,
                        )
                    {
                        continue;
                    }
                    let actual = self.expression(argument, variables)?;
                    if let Some(actual) = actual
                        && !generic_click_types_compatible(&actual, &expected)
                    {
                        return Err(ClickError::new(format!(
                            "constructor `{}::{}` argument {index} expects {}, got {} in {context}",
                            definition.name(),
                            variant.name(),
                            describe_click_type(&expected),
                            describe_click_type(&actual)
                        )));
                    }
                }
                Ok(Some(ClickType::Algebraic(algebraic_type.clone())))
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => Ok(variables.get(name).cloned()),
            SyntaxTerm::QualifiedC { .. }
            | SyntaxTerm::CUnary { .. }
            | SyntaxTerm::MemoryLoad { .. }
            | SyntaxTerm::ProgramExpression(_) => infer_contract_expression_type(
                expression,
                &variables.program_value_types,
                self.click_functions,
                context,
            )
            .map(|interface_type| interface_type.map(ClickType::Program)),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.expression(inner, variables),
            SyntaxTerm::BitwiseNot(inner) => {
                let actual = self.expression(inner, variables)?;
                if actual
                    .as_ref()
                    .is_some_and(|click_type| !matches!(click_type, ClickType::Program(_)))
                {
                    return Err(ClickError::new(format!(
                        "C operator cannot be applied to a generic or algebraic value in {context}"
                    )));
                }
                Ok(actual)
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let Some(ClickType::Algebraic(application)) =
                    self.expression(scrutinee, variables)?
                else {
                    return Ok(None);
                };
                let definition = self.definitions[application.name.as_str()];
                let mut result_type = None;
                for arm in arms {
                    let variant = definition
                        .variants()
                        .iter()
                        .find(|variant| variant.name() == arm.variant)
                        .expect("match variants were validated before generic inference");
                    let scope = variables.scope();
                    for (binding, field) in arm.bindings.iter().zip(variant.fields()) {
                        variables.bind(
                            binding,
                            Some(instantiate_field_type(definition, &application, field)?),
                        );
                    }
                    let actual = self.expression(&arm.body, variables);
                    variables.end(scope);
                    let actual = actual?;
                    // An arm of Integer and an arm of a C integer, `0`, are
                    // Integer.
                    if let (Some(expected), Some(actual)) = (&result_type, &actual)
                        && integer_with_program_integer(expected, actual)
                    {
                        result_type = Some(ClickType::Integer);
                        continue;
                    }
                    if let (Some(expected), Some(actual)) = (&result_type, &actual)
                        && !generic_click_types_compatible(actual, expected)
                    {
                        return Err(ClickError::new(format!(
                            "generic match has incompatible arm types {} and {} in {context}",
                            describe_click_type(expected),
                            describe_click_type(actual)
                        )));
                    }
                    result_type = result_type.or(actual);
                }
                Ok(result_type)
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.proposition(condition, variables, &BTreeMap::new())?;
                let then_type = self.expression(then_branch, variables)?;
                let else_type = self.expression(else_branch, variables)?;
                if let (Some(then_type), Some(else_type)) = (&then_type, &else_type)
                    && !generic_click_types_compatible(then_type, else_type)
                {
                    return Err(ClickError::new(format!(
                        "conditional branches have types {} and {} in {context}",
                        describe_click_type(then_type),
                        describe_click_type(else_type)
                    )));
                }
                Ok(then_type.or(else_type))
            }
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let value_type = self.expression(value, variables)?;
                if let (Some(expected), Some(actual)) = (click_type, &value_type)
                    && !generic_click_types_compatible(actual, expected)
                {
                    return Err(ClickError::new(format!(
                        "let binding `{name}` expects {}, got {} in {context}",
                        describe_click_type(expected),
                        describe_click_type(actual)
                    )));
                }
                let scope = variables.scope();
                if let Some(value_type) = click_type.clone().or(value_type) {
                    variables.bind(name, Some(value_type));
                }
                let body_type = self.expression(body, variables);
                variables.end(scope);
                body_type
            }
            SyntaxTerm::Call { name, .. } if name == "to_integer" => Ok(Some(ClickType::Integer)),
            SyntaxTerm::Call { name, arguments } => {
                let Some(function) = self.click_functions.get(name) else {
                    return Ok(None);
                };
                let actual_types = arguments
                    .iter()
                    .map(|argument| self.expression(argument, variables))
                    .collect::<Result<Vec<_>, _>>()?;
                let substitution = if function.type_parameters.is_empty() {
                    None
                } else {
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
                substitution
                    .as_ref()
                    .map(|substitution| {
                        generics::instantiate_click_type(&function.return_type, substitution)
                            .map(Some)
                            .map_err(ClickError::new)
                    })
                    .unwrap_or_else(|| Ok(Some(function.return_type.clone())))
            }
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
            | SyntaxTerm::Index(left, right)
            | SyntaxTerm::SequenceConcat(left, right) => {
                let left_type = self.expression(left, variables)?;
                let right_type = self.expression(right, variables)?;
                // Integer arithmetic, `length(rest) + 1`, is Integer, a C
                // integer operand read as an Integer.
                let arithmetic = matches!(
                    expression,
                    SyntaxTerm::Add(..)
                        | SyntaxTerm::Subtract(..)
                        | SyntaxTerm::Multiply(..)
                        | SyntaxTerm::Divide(..)
                        | SyntaxTerm::Remainder(..)
                );
                if arithmetic
                && left_type
                    .iter()
                    .chain(right_type.iter())
                    .any(|click_type| *click_type == ClickType::Integer)
                && left_type
                    .iter()
                    .chain(right_type.iter())
                    .all(|click_type| {
                        *click_type == ClickType::Integer
                            || matches!(click_type, ClickType::Program(interface_type) if interface_type.is_c_integer())
                    })
            {
                return Ok(Some(ClickType::Integer));
            }
                if left_type
                    .iter()
                    .chain(right_type.iter())
                    .any(|click_type| !matches!(click_type, ClickType::Program(_)))
                {
                    return Err(ClickError::new(format!(
                        "C operator cannot be applied to a generic or algebraic value in {context}"
                    )));
                }
                infer_contract_expression_type(
                    expression,
                    &variables.program_value_types,
                    self.click_functions,
                    context,
                )
                .map(|interface_type| interface_type.map(ClickType::Program))
            }
            SyntaxTerm::SequenceLiteral(_)
            | SyntaxTerm::RangeFold { .. }
            | SyntaxTerm::Field { .. }
            | SyntaxTerm::ArrayIndex { .. }
            | SyntaxTerm::ResourceCount(_)
            | SyntaxTerm::ResourceWildcard => Ok(None),
        }
    }

    fn proposition(
        &self,
        proposition: &SyntaxProposition,
        variables: &mut ScopedTypes,
        predicates: &BTreeMap<&str, &PredicateDefinition>,
    ) -> Result<(), ClickError> {
        let mut pending = vec![proposition];
        while let Some(proposition) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match proposition {
                SyntaxProposition::And(left, right)
                | SyntaxProposition::Or(left, right)
                | SyntaxProposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxProposition::Not(body)
                | SyntaxProposition::At {
                    proposition: body, ..
                } => pending.push(body),
                proposition => self.proposition_one(proposition, variables, predicates)?,
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn proposition_one(
        &self,
        proposition: &SyntaxProposition,
        variables: &mut ScopedTypes,
        predicates: &BTreeMap<&str, &PredicateDefinition>,
    ) -> Result<(), ClickError> {
        let context = self.context;
        match proposition {
            SyntaxProposition::Value(expression) => {
                let actual = self.expression(expression, variables)?;
                if matches!(
                    actual,
                    Some(ClickType::Proposition) | Some(ClickType::Program(InterfaceType::Bool))
                ) {
                    Ok(())
                } else {
                    Err(ClickError::new(
                        "a proposition application must produce Prop or Bool",
                    ))
                }
            }
            SyntaxProposition::Comparison {
                operator,
                left,
                right,
            } => {
                let left = self.expression(left, variables)?;
                let right = self.expression(right, variables)?;
                if let (Some(left), Some(right)) = (&left, &right)
                    && !generic_click_types_compatible(left, right)
                    && !integer_with_program_integer(left, right)
                {
                    return Err(ClickError::new(format!(
                        "comparison has types {} and {} in {context}",
                        describe_click_type(left),
                        describe_click_type(right)
                    )));
                }
                if !matches!(
                    operator,
                    ComparisonOperator::Equal | ComparisonOperator::NotEqual
                ) && left.iter().chain(right.iter()).any(|click_type| {
                    !matches!(click_type, ClickType::Program(_) | ClickType::Integer)
                }) {
                    return Err(ClickError::new(format!(
                        "ordering is not defined for a generic or algebraic value in {context}"
                    )));
                }
                Ok(())
            }
            SyntaxProposition::PredicateCall { name, arguments } => {
                let Some(predicate) = predicates.get(name.as_str()) else {
                    return Ok(());
                };
                let actual_types = arguments
                    .iter()
                    .map(|argument| self.expression(argument, variables))
                    .collect::<Result<Vec<_>, _>>()?;
                if !predicate.type_parameters().is_empty() {
                    generics::infer_type_substitution(
                        "predicate",
                        name,
                        predicate.type_parameters(),
                        predicate
                            .parameters()
                            .iter()
                            .map(|parameter| parameter.click_type()),
                        arguments,
                        actual_types,
                    )
                    .map_err(ClickError::new)?;
                }
                Ok(())
            }
            SyntaxProposition::And(..)
            | SyntaxProposition::Or(..)
            | SyntaxProposition::Implies(..)
            | SyntaxProposition::Not(..)
            | SyntaxProposition::At { .. } => {
                unreachable!("logical propositions are handled iteratively")
            }
            SyntaxProposition::FloatClassification { expression, .. }
            | SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => {
                let _ = self.expression(expression, variables)?;
                Ok(())
            }
            SyntaxProposition::RangeAll { body, .. } | SyntaxProposition::RangeAny { body, .. } => {
                self.proposition(body, variables, predicates)
            }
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
                let scope = variables.scope();
                variables.bind(name, Some(interface_type.clone()));
                let result = self.proposition(body, variables, predicates);
                variables.end(scope);
                result
            }
            SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. } => Ok(()),
        }
    }
}

fn match_field_type(
    definition: &AlgebraicTypeDefinition,
    application: &AlgebraicTypeApplication,
    field: &AlgebraicFieldType,
    program: Option<&crate::kernel::AlgebraicType>,
    variant: &str,
    index: usize,
) -> Result<ClickType, ClickError> {
    if let AlgebraicFieldType::C { interface_type, .. } = field
        && interface_type.is_thin_pointer()
        && let Some(ty) = program.and_then(|schema| schema.program_field_type(variant, index))
        && ty.is_thin_pointer()
    {
        return Ok(ClickType::Program(InterfaceType::from(ty)));
    }
    instantiate_field_type(definition, application, field)
}

pub(in crate::surface) fn instantiate_field_type(
    definition: &AlgebraicTypeDefinition,
    application: &AlgebraicTypeApplication,
    field: &AlgebraicFieldType,
) -> Result<ClickType, ClickError> {
    match field {
        AlgebraicFieldType::Integer => Ok(ClickType::Integer),
        AlgebraicFieldType::C { interface_type, .. } => {
            // Reading an enum field and constructing the enclosing record
            // use the same instantiated datatype, including its arguments.
            if let Some(application) =
                AlgebraicTypeApplication::of_enum_interface_type(*interface_type)
            {
                return Ok(ClickType::Algebraic(application));
            }
            let Some(name) = definition.field_parameter(*interface_type) else {
                return Ok(ClickType::Program(*interface_type));
            };
            let element = definition
                .type_parameters()
                .iter()
                .position(|p| p == name)
                .and_then(|index| application.arguments.get(index))
                .ok_or_else(|| ClickError::new(format!("unresolved type parameter `{name}`")))?;
            let ty = crate::surface::generics::program_element_type(element).ok_or_else(|| {
                ClickError::new(format!(
                    "`{name}*` needs `{name}` to be a C scalar type; `{}` is not",
                    crate::surface::validation::describe_click_type(element)
                ))
            })?;
            Ok(ClickType::Program(interface_type.map_leaf(|_| ty)))
        }
        AlgebraicFieldType::Parameter(name) => definition
            .type_parameters()
            .iter()
            .position(|parameter| parameter == name)
            .and_then(|index| application.arguments.get(index))
            .cloned()
            .ok_or_else(|| ClickError::new(format!("unresolved type parameter `{name}`"))),
        AlgebraicFieldType::Algebraic { name, arguments } => {
            let arguments = arguments
                .iter()
                .map(|argument| instantiate_field_type(definition, application, argument))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(ClickType::Algebraic(AlgebraicTypeApplication {
                rigid: false,
                name: name.clone(),
                arguments,
            }))
        }
    }
}

pub(super) fn validate_type_application(
    application: &AlgebraicTypeApplication,
    definitions: &dyn DeclarationMap<AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    if application.rigid {
        return Ok(());
    }
    let definition = definitions
        .selected(application.name.as_str())
        .ok_or_else(|| {
            ClickError::new(format!(
                "unknown algebraic datatype `{}` in {context}",
                application.name
            ))
        })?;
    if application.arguments.len() != definition.type_parameters().len() {
        return Err(ClickError::new(format!(
            "algebraic datatype `{}` expects {} type argument(s), got {} in {context}",
            definition.name(),
            definition.type_parameters().len(),
            application.arguments.len()
        )));
    }
    for argument in &application.arguments {
        match argument {
            ClickType::Resource => {
                return Err(ClickError::new("Resource is not an algebraic field type"));
            }
            ClickType::Proposition | ClickType::Function { .. } => {
                return Err(ClickError::new(
                    "specification function fields are not supported",
                ));
            }
            ClickType::Parameter(_) => {}
            ClickType::Program(interface_type)
                if algebraic_field_c_type_supported(*interface_type) => {}
            ClickType::Integer => {}
            ClickType::Program(interface_type) => {
                return Err(ClickError::new(format!(
                    "{} is not a valid algebraic datatype argument in {context}",
                    describe_interface_type(*interface_type)
                )));
            }
            ClickType::Algebraic(nested) => {
                validate_type_application(nested, definitions, context)?;
            }
        }
    }
    Ok(())
}

/// The note on a refused arithmetic argument that its conversion is
/// written: one that can change the value is never implicit.
pub(super) fn written_conversion_hint(actual: InterfaceType, expected: InterfaceType) -> String {
    if actual.is_c_arithmetic() && expected.is_c_arithmetic() {
        format!(
            "; a conversion that can change the value is written, as in `({}) ...`",
            describe_interface_type(expected)
        )
    } else {
        String::new()
    }
}
