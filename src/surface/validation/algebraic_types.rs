use super::*;
use crate::surface::parser::algebraic_field_c_type_supported;
use crate::surface::scoped_names::Scope;

/// Scalar validation reads C carriers; generic inference additionally needs
/// the declared struct identity of bindings. Keep that metadata in the same
/// lexical scope so a scalar lookup cannot erase a generic argument's type.
/// Every binding is logged in both tables, so their scopes end together.
#[derive(Default)]
struct AlgebraicVariables {
    interface_types: ScopedBinders<InterfaceType>,
    nominal_types: ScopedBinders<ClickType>,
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
        if include_result && signature.return_type() != InterfaceType::Void {
            variables.bind("result", signature.return_click_type());
        }
        variables
    }

    fn parameters(parameters: &[FunctionParameter]) -> Self {
        let mut variables = Self::default();
        for parameter in parameters {
            variables.bind(parameter.name(), parameter.click_type_with_object_class());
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

    /// Binds `name` to `click_type` until the open scope ends. A type with
    /// no C carrier hides the name instead.
    fn bind(&mut self, name: impl Into<SurfaceBinder>, click_type: ClickType) {
        let name = name.into();
        match click_type.interface_type() {
            Some(interface_type) => self.interface_types.bind(&name, interface_type),
            None => self.interface_types.hide(&name),
        }
        if matches!(name, SurfaceBinder::Generated(_))
            || matches!(
                click_type,
                ClickType::CObjectPointer { .. } | ClickType::Function { .. } | ClickType::Integer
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

    /// Hides `name` until the open scope ends.
    fn hide(&mut self, name: impl Into<SurfaceBinder>) {
        let name = name.into();
        self.interface_types.hide(&name);
        self.nominal_types.hide(name);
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
            SyntaxTerm::Lambda {
                parameters, result, ..
            } => return Ok(Some(lambdas::signature(parameters, result))),

            SyntaxTerm::Field {
                pointee_struct: Some(struct_name),
                lowered,
                ..
            } => {
                if let Some(interface_type) = infer_program_expression_type(lowered, self) {
                    return Ok(Some(ClickType::CObjectPointer {
                        interface_type,
                        struct_name: struct_name.clone(),
                    }));
                }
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
                            .map(|argument| self.argument_type(argument, functions, context))
                            .collect::<Result<Vec<_>, _>>()?;
                        let substitution = generics::infer_type_substitution(
                            "function",
                            name,
                            &function.type_parameters,
                            function
                                .parameters
                                .iter()
                                .map(ClickFunctionParameterType::click_type_with_object_class),
                            actual_types,
                        )
                        .map_err(ClickError::new)?;
                        generics::instantiate_click_type(&function.return_type, &substitution)
                            .map_err(ClickError::new)?
                    };
                    return Ok(Some(result));
                }
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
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

/// Whether `expression` is an integer literal, possibly negated, which
/// takes the type its context gives it.
fn is_integer_literal(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::IntegerLiteral(_) => true,
        SyntaxTerm::Negate(inner) => matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)),
        _ => false,
    }
}

fn is_deep_literal_add(expression: &SyntaxTerm) -> bool {
    let mut operands = 0;
    let mut current = expression;
    while let SyntaxTerm::Add(left, right) = current {
        if !matches!(right.as_ref(), SyntaxTerm::IntegerLiteral(_)) {
            return false;
        }
        operands += 1;
        current = left;
    }
    operands > 128 && matches!(current, SyntaxTerm::IntegerLiteral(_))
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
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => {
                    parameters.push(FunctionParameter {
                        name: name.clone(),
                        click_type: ty.clone(),
                        struct_name: None,
                        function_pointer_signature: None,
                        constant: false,
                        pointee_constant: false,
                        reference: false,
                    })
                }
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

pub(super) fn validate_algebraic_type_declarations(file: &ClickFile) -> Result<(), ClickError> {
    checked_algebraic_declarations(&combined_algebraic_type_definitions(file)?).map(|_| ())
}

pub(super) fn checked_algebraic_declarations(
    algebraic_definitions: &[AlgebraicTypeDefinition],
) -> Result<BTreeMap<&str, &AlgebraicTypeDefinition>, ClickError> {
    let mut names = BTreeSet::new();
    for definition in algebraic_definitions {
        if !names.insert(definition.name().to_string()) {
            return Err(ClickError::new(format!(
                "duplicate algebraic datatype definition `{}`",
                definition.name()
            )));
        }
        if definition.variants().is_empty() && !definition.is_primitive() {
            return Err(ClickError::new(format!(
                "algebraic datatype `{}` must declare at least one variant",
                definition.name()
            )));
        }
    }
    let definitions = algebraic_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    for definition in algebraic_definitions {
        generics::validate_type_parameter_list(
            "algebraic datatype",
            definition.name(),
            definition.type_parameters(),
        )?;
        let mut parameters = BTreeSet::new();
        for parameter in definition.type_parameters() {
            parameters.insert(parameter.as_str());
        }
        let mut variants = BTreeSet::new();
        for variant in definition.variants() {
            if !variants.insert(variant.name()) {
                return Err(ClickError::new(format!(
                    "algebraic datatype `{}` repeats variant `{}`",
                    definition.name(),
                    variant.name()
                )));
            }
            for field in variant.fields() {
                validate_algebraic_field_declaration(
                    definition,
                    variant,
                    field,
                    &parameters,
                    &definitions,
                )?;
            }
        }
    }
    validate_recursive_algebraic_declarations(&definitions)?;
    Ok(definitions)
}

fn validate_algebraic_field_declaration(
    owner: &AlgebraicTypeDefinition,
    variant: &AlgebraicVariantDefinition,
    field: &AlgebraicFieldType,
    parameters: &BTreeSet<&str>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
) -> Result<(), ClickError> {
    match field {
        AlgebraicFieldType::Parameter(name) if parameters.contains(name.as_str()) => Ok(()),
        AlgebraicFieldType::Parameter(name) => Err(ClickError::new(format!(
            "variant `{}::{}` uses unknown type parameter `{name}`",
            owner.name(),
            variant.name()
        ))),
        AlgebraicFieldType::ParameterPointer(name) if parameters.contains(name.as_str()) => Ok(()),
        AlgebraicFieldType::ParameterPointer(name) => Err(ClickError::new(format!(
            "variant `{}::{}` uses unknown type parameter `{name}`",
            owner.name(),
            variant.name()
        ))),
        AlgebraicFieldType::Integer => Ok(()),
        AlgebraicFieldType::C { .. } => Ok(()),
        AlgebraicFieldType::Algebraic { name, arguments } => {
            let nested = definitions.get(name.as_str()).ok_or_else(|| {
                ClickError::new(format!(
                    "variant `{}::{}` uses unknown algebraic datatype `{name}`",
                    owner.name(),
                    variant.name()
                ))
            })?;
            // The kernel reads a primitive type as a rigid type of its own,
            // which a datatype's field schema does not yet carry.
            if nested.is_primitive() {
                return Err(ClickError::new(format!(
                    "variant `{}::{}` holds the Click library primitive type `{name}`, which a `spec enum` field cannot hold yet",
                    owner.name(),
                    variant.name()
                )));
            }
            if arguments.len() != nested.type_parameters().len() {
                return Err(ClickError::new(format!(
                    "algebraic datatype `{name}` expects {} type argument(s), got {} in variant `{}::{}`",
                    nested.type_parameters().len(),
                    arguments.len(),
                    owner.name(),
                    variant.name()
                )));
            }
            for argument in arguments {
                validate_algebraic_field_declaration(
                    owner,
                    variant,
                    argument,
                    parameters,
                    definitions,
                )?;
            }
            Ok(())
        }
    }
}

fn collect_algebraic_field_dependencies<'a>(
    field: &'a AlgebraicFieldType,
    dependencies: &mut BTreeSet<&'a str>,
) {
    if let AlgebraicFieldType::Algebraic { name, arguments } = field {
        dependencies.insert(name);
        for argument in arguments {
            collect_algebraic_field_dependencies(argument, dependencies);
        }
    }
}

fn validate_recursive_algebraic_declarations(
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
) -> Result<(), ClickError> {
    let components = algebraic_recursive_components(definitions);
    for definition in definitions.values() {
        for variant in definition.variants() {
            for field in variant.fields() {
                validate_regular_recursive_occurrences(definition, variant, field, &components)?;
            }
        }
    }

    let mut grounded = BTreeSet::new();
    loop {
        let before = grounded.len();
        for definition in definitions.values() {
            // A primitive type has values without constructors.
            if definition.is_primitive()
                || definition.variants().iter().any(|variant| {
                    variant
                        .fields()
                        .iter()
                        .all(|field| algebraic_field_is_grounded(field, &grounded))
                })
            {
                grounded.insert(definition.name());
            }
        }
        if grounded.len() == before {
            break;
        }
    }
    if let Some(definition) = definitions
        .values()
        .find(|definition| !grounded.contains(definition.name()))
    {
        return Err(ClickError::new(format!(
            "recursive algebraic datatype `{}` has no finite constructor value",
            definition.name()
        )));
    }
    Ok(())
}

fn validate_regular_recursive_occurrences(
    owner: &AlgebraicTypeDefinition,
    variant: &AlgebraicVariantDefinition,
    field: &AlgebraicFieldType,
    components: &BTreeMap<&str, usize>,
) -> Result<(), ClickError> {
    let AlgebraicFieldType::Algebraic { name, arguments } = field else {
        return Ok(());
    };
    if components.get(name.as_str()) == components.get(owner.name())
        && !arguments_preserve_owner_parameters(arguments, owner.type_parameters())
    {
        return Err(ClickError::new(format!(
            "recursive algebraic datatype occurrence in variant `{}::{}` must preserve type parameters exactly",
            owner.name(),
            variant.name()
        )));
    }
    for argument in arguments {
        validate_regular_recursive_occurrences(owner, variant, argument, components)?;
    }
    Ok(())
}

fn algebraic_recursive_components<'a>(
    definitions: &BTreeMap<&'a str, &'a AlgebraicTypeDefinition>,
) -> BTreeMap<&'a str, usize> {
    fn visit_forward<'a>(
        current: &'a str,
        graph: &BTreeMap<&'a str, BTreeSet<&'a str>>,
        visited: &mut BTreeSet<&'a str>,
        order: &mut Vec<&'a str>,
    ) {
        if !visited.insert(current) {
            return;
        }
        for dependency in &graph[current] {
            visit_forward(dependency, graph, visited, order);
        }
        order.push(current);
    }

    fn visit_reverse<'a>(
        current: &'a str,
        reverse: &BTreeMap<&'a str, BTreeSet<&'a str>>,
        component: usize,
        components: &mut BTreeMap<&'a str, usize>,
    ) {
        if components.contains_key(current) {
            return;
        }
        components.insert(current, component);
        for dependency in &reverse[current] {
            visit_reverse(dependency, reverse, component, components);
        }
    }

    let mut graph = BTreeMap::new();
    let mut reverse: BTreeMap<_, _> = definitions
        .keys()
        .copied()
        .map(|name| (name, BTreeSet::new()))
        .collect();
    for (name, definition) in definitions {
        let mut dependencies = BTreeSet::new();
        for field in definition
            .variants()
            .iter()
            .flat_map(AlgebraicVariantDefinition::fields)
        {
            collect_algebraic_field_dependencies(field, &mut dependencies);
        }
        for dependency in &dependencies {
            reverse
                .get_mut(dependency)
                .expect("algebraic dependencies were validated")
                .insert(*name);
        }
        graph.insert(*name, dependencies);
    }

    let mut order = Vec::new();
    let mut visited = BTreeSet::new();
    for name in definitions.keys().copied() {
        visit_forward(name, &graph, &mut visited, &mut order);
    }
    let mut components = BTreeMap::new();
    for name in order.into_iter().rev() {
        if !components.contains_key(name) {
            let component = components.len();
            visit_reverse(name, &reverse, component, &mut components);
        }
    }
    components
}

fn arguments_preserve_owner_parameters(
    arguments: &[AlgebraicFieldType],
    parameters: &[String],
) -> bool {
    arguments.len() == parameters.len()
        && arguments.iter().zip(parameters).all(|(argument, parameter)| {
            matches!(argument, AlgebraicFieldType::Parameter(name) if name == parameter)
        })
}

fn algebraic_field_is_grounded(field: &AlgebraicFieldType, grounded: &BTreeSet<&str>) -> bool {
    match field {
        AlgebraicFieldType::Parameter(_)
        | AlgebraicFieldType::ParameterPointer(_)
        | AlgebraicFieldType::Integer
        | AlgebraicFieldType::C { .. } => true,
        AlgebraicFieldType::Algebraic { name, .. } => grounded.contains(name.as_str()),
    }
}

/// Checks each resource definition's field names, field types, witnesses and
/// parameter types. Declaration expansion runs this before it resolves field
/// schemas, so a malformed field reports its own cause.
pub(in crate::surface) fn validate_resource_fields(file: &ClickFile) -> Result<(), ClickError> {
    let algebraic_definitions = combined_algebraic_type_definitions(file)?;
    let definitions = algebraic_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    validate_resource_field_declarations(file, &definitions)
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

pub(super) fn validate_algebraic_type_uses(
    file: &ClickFile,
    click_functions: &mut BinderMap<ClickFunctionType>,
) -> Result<(), ClickError> {
    let algebraic_definitions = combined_algebraic_type_definitions(file)?;
    let predicates = combined_predicate_definitions(file)?;
    let functions = combined_click_function_definitions(file)?;
    let theorems = combined_theorem_definitions(file)?;
    let definitions = algebraic_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    let predicate_types = predicates
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();

    for (kind, name, parameters) in predicates
        .iter()
        .map(|definition| ("predicate", definition.name(), definition.parameters()))
        .chain(
            functions
                .iter()
                .map(|definition| ("function", definition.name(), definition.parameters())),
        )
        .chain(
            theorems
                .iter()
                .map(|definition| ("theorem", definition.name(), definition.parameters())),
        )
    {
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
    for definition in &functions {
        if let ClickType::Algebraic(application) = definition.return_type() {
            validate_type_application(
                application,
                &definitions,
                &format!("function `{}` result", definition.name()),
            )?;
        }
    }
    validate_resource_field_declarations(file, &definitions)?;

    for definition in &predicates {
        let mut variables = AlgebraicVariables::parameters(definition.parameters());
        validate_algebraic_proposition(
            definition.body(),
            &mut variables,
            click_functions,
            &predicate_types,
            &definitions,
            &format!("predicate `{}`", definition.name()),
        )?;
        if !definition.type_parameters().is_empty() {
            let click_variables: BinderMap<ClickType> = definition
                .parameters()
                .iter()
                .map(|parameter| {
                    (
                        parameter.name().to_string(),
                        parameter.click_type_with_object_class(),
                    )
                })
                .collect();
            validate_generic_proposition_types(
                definition.body(),
                &mut ScopedTypes::new(click_variables),
                click_functions,
                &predicate_types,
                &definitions,
                &format!("predicate `{}`", definition.name()),
            )?;
        }
    }
    for definition in &functions {
        // A library primitive operation has no body to check; its
        // signature is its whole surface meaning.
        let Some(body) = definition.body() else {
            continue;
        };
        with_function_parameter_types(
            definition.parameters(),
            click_functions,
            |click_functions| {
                let mut variables = AlgebraicVariables::parameters(definition.parameters());
                let body_type = validate_algebraic_expression(
                    body,
                    &mut variables,
                    click_functions,
                    &predicate_types,
                    &definitions,
                    &format!("function `{}`", definition.name()),
                )?;
                if matches!(
                    definition.return_type(),
                    ClickType::Program(_)
                        | ClickType::CObjectPointer { .. }
                        | ClickType::Integer
                        | ClickType::Proposition
                ) {
                    let click_variables: BinderMap<ClickType> = definition
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            (
                                parameter.name().to_string(),
                                parameter.click_type_with_object_class(),
                            )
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
                        return Err(ClickError::new(format!(
                    "pure function `{}` reads the C object `{object}` by name; a pure function body may read only its parameters, so pass the object's value as an argument",
                    definition.name()
                )).with_kind(ClickErrorKind::Type));
                    }
                    if definition.return_type() != &ClickType::Proposition {
                        require_scalar_return_value(
                            body,
                            definition.return_type(),
                            &mut ScopedTypes::new(click_variables),
                            click_functions,
                            &definitions,
                            &format!("function `{}`", definition.name()),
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
                    (ClickType::Program(_) | ClickType::CObjectPointer { .. }, Some(actual)) => {
                        return Err(ClickError::new(format!(
                            "function `{}` returns a C value, but its body has algebraic type {}",
                            definition.name(),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (ClickType::Program(_) | ClickType::CObjectPointer { .. }, None) => {}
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
                            (
                                parameter.name().to_string(),
                                parameter.click_type_with_object_class(),
                            )
                        })
                        .collect();
                    let actual = infer_generic_expression_type(
                        body,
                        &mut ScopedTypes::new(click_variables),
                        click_functions,
                        &definitions,
                        &format!("function `{}`", definition.name()),
                    )?;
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
    for theorem in &theorems {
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
                                match (index.as_ref(), parameter.click_type_with_object_class()) {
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
                    validate_algebraic_proposition(
                        requirement,
                        &mut variables,
                        click_functions,
                        &predicate_types,
                        &definitions,
                        &format!("theorem `{}` requirement", theorem.name()),
                    )?;
                    if !theorem.type_parameters().is_empty() {
                        validate_generic_proposition_types(
                            requirement,
                            &mut click_variables,
                            click_functions,
                            &predicate_types,
                            &definitions,
                            &format!("theorem `{}` requirement", theorem.name()),
                        )?;
                    }
                }
                for ensure in theorem.ensures() {
                    if let Ensure::Proposition(proposition) = ensure.ensure() {
                        validate_algebraic_proposition(
                            proposition,
                            &mut variables,
                            click_functions,
                            &predicate_types,
                            &definitions,
                            &format!("theorem `{}` ensure", theorem.name()),
                        )?;
                        if !theorem.type_parameters().is_empty() {
                            validate_generic_proposition_types(
                                proposition,
                                &mut click_variables,
                                click_functions,
                                &predicate_types,
                                &definitions,
                                &format!("theorem `{}` ensure", theorem.name()),
                            )?;
                        }
                    }
                }
            }
            Ok(())
        })?;
    }
    let resource_definitions = combined_resource_definitions(file)?;
    let resource_definition_map: BTreeMap<_, _> = resource_definitions
        .iter()
        .map(|definition| (definition.name(), definition))
        .collect();
    for definition in file.resource_definitions() {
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
                validate_algebraic_proposition(
                    condition,
                    &mut variables,
                    click_functions,
                    &predicate_types,
                    &definitions,
                    &format!("resource `{}` condition", definition.name()),
                )?;
            }
            for fact in body.facts() {
                validate_algebraic_proposition(
                    fact,
                    &mut variables,
                    click_functions,
                    &predicate_types,
                    &definitions,
                    &format!("resource `{}` fact", definition.name()),
                )?;
            }
        }
    }
    for function in file.function_blocks().iter().chain(
        file.tactic_definitions()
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
            validate_algebraic_proposition(
                requirement,
                &mut requires_variables,
                click_functions,
                &predicate_types,
                &definitions,
                &format!("requires clause in `{}`", function.signature().name()),
            )?;
        }
        for ensure in function.ensures() {
            if let Ensure::Proposition(proposition) = ensure.ensure() {
                validate_algebraic_proposition(
                    proposition,
                    &mut ensures_variables,
                    click_functions,
                    &predicate_types,
                    &definitions,
                    &format!("ensures clause in `{}`", function.signature().name()),
                )?;
            }
        }
    }
    Ok(())
}

fn validate_algebraic_proposition(
    proposition: &SyntaxProposition,
    variables: &mut AlgebraicVariables,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            proposition => validate_algebraic_proposition_one(
                proposition,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?,
        }
    }
    Ok(())
}

#[inline(never)]
fn validate_algebraic_proposition_one(
    proposition: &SyntaxProposition,
    variables: &mut AlgebraicVariables,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    match proposition {
        SyntaxProposition::Value(expression) => {
            validate_algebraic_expression(
                expression,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            Ok(())
        }
        SyntaxProposition::Comparison { left, right, .. } => {
            let left_type = validate_algebraic_expression(
                left,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            let right_type = validate_algebraic_expression(
                right,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            // An algebraic value compares only with one of its own type:
            // never with a mathematical Integer or a C scalar.
            let other = match (&left_type, &right_type) {
                (Some(algebraic), None) => Some((algebraic, right)),
                (None, Some(algebraic)) => Some((algebraic, left)),
                _ => None,
            };
            if let Some((algebraic, other)) = other {
                let described = match variables.argument_type(other, click_functions, context)? {
                    Some(ClickType::Integer) if !is_integer_literal(other) => {
                        Some("Integer".to_string())
                    }
                    Some(ClickType::Program(actual)) => Some(describe_interface_type(actual)),
                    _ if is_integer_literal(other) => Some("an integer literal".to_string()),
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
        } => validate_algebraic_expression(
            expression,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        )
        .map(|_| ()),
        SyntaxProposition::And(left, right)
        | SyntaxProposition::Or(left, right)
        | SyntaxProposition::Implies(left, right) => {
            let _ = (left, right);
            unreachable!("binary propositions are handled iteratively")
        }
        SyntaxProposition::Not(body)
        | SyntaxProposition::At {
            proposition: body, ..
        } => validate_algebraic_proposition(
            body,
            variables,
            click_functions,
            predicates,
            definitions,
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
            if let ClickType::Algebraic(application) = interface_type {
                return validate_algebraic_quantifier_body(
                    name,
                    application,
                    body,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                );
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
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => {
                    variables.bind(name, interface_type.clone());
                }
                ClickType::Integer => variables.hide(name),
                ClickType::Algebraic(_) => unreachable!("handled above"),
                ClickType::Proposition | ClickType::Function { .. } | ClickType::Parameter(_) => {
                    unreachable!("refused above")
                }
            }
            let result = validate_algebraic_proposition(
                body,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            );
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
            validate_algebraic_expression(
                start,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            validate_algebraic_expression(
                end,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            // The variable has the bounds' type: `(0u64..n)` ranges over
            // `uint64`, `(0..n)` over `int32`.
            let mut item_type = InterfaceType::Int32;
            for bound in [start, end] {
                if let Some(ClickType::Program(bound_type)) =
                    variables.argument_type(bound, click_functions, context)?
                    && bound_type != InterfaceType::Int32
                {
                    item_type = bound_type;
                }
            }
            let scope = variables.scope();
            variables.insert(item, item_type);
            let result = validate_algebraic_proposition(
                body,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            );
            variables.end(scope);
            result
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            let definition = predicates.get(name.as_str()).copied();
            let actual_types = arguments
                .iter()
                .map(|argument| {
                    let algebraic = validate_algebraic_expression(
                        argument,
                        variables,
                        click_functions,
                        predicates,
                        definitions,
                        context,
                    )?;
                    Ok(match algebraic {
                        Some(application) => Some(ClickType::Algebraic(application)),
                        None => variables.argument_type(argument, click_functions, context)?,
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
                            .map(|parameter| parameter.click_type().clone()),
                        actual_types.clone(),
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
                match (expected.click_type(), actual) {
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
                    (ClickType::Algebraic(expected), Some(ClickType::Algebraic(actual)))
                        if expected == &actual => {}
                    (ClickType::Algebraic(expected), Some(ClickType::Algebraic(actual))) => {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index} expects {}, got {} in {context}",
                            describe_click_type(&ClickType::Algebraic(expected.clone())),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (ClickType::Algebraic(expected), _) => {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index} expects {}, got a C value in {context}",
                            describe_click_type(&ClickType::Algebraic(expected.clone()))
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(ClickType::Algebraic(actual)),
                    ) => {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index} expects {}, got {} in {context}",
                            describe_interface_type(*expected),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (ClickType::Integer, Some(ClickType::Integer)) => {}
                    (ClickType::Integer, _) => {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index} expects Integer in {context}"
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        _,
                    ) if arguments
                        .get(index)
                        .and_then(|argument| literal_fits(argument, *expected))
                        == Some(true) => {}
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        _,
                    ) if arguments
                        .get(index)
                        .and_then(|argument| literal_fits(argument, *expected))
                        == Some(false) =>
                    {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index}: `{}` is not a value of {} in {context}; a conversion that can change the value is written, as in `({}) ...`",
                            crate::surface::diagnostics::describe_contract_expression(
                                &arguments[index]
                            ),
                            describe_interface_type(*expected),
                            describe_interface_type(*expected)
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(ClickType::Integer),
                    ) => {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index} expects {}, got Integer in {context}",
                            describe_interface_type(*expected),
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(ClickType::Program(actual)),
                    ) if !click_argument_types_compatible(actual, *expected) => {
                        return Err(ClickError::new(format!(
                            "predicate `{name}` argument {index} expects {}, got {} in {context}{}",
                            describe_interface_type(*expected),
                            describe_interface_type(actual),
                            written_conversion_hint(actual, *expected)
                        )));
                    }
                    (ClickType::Program(_) | ClickType::CObjectPointer { .. }, _) => {}
                }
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
fn validate_algebraic_quantifier_body(
    name: &SurfaceBinder,
    application: &AlgebraicTypeApplication,
    body: &SyntaxProposition,
    variables: &mut AlgebraicVariables,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    let scope = variables.scope();
    variables.hide(name);
    let substitutions = BTreeMap::from([(
        name.to_string(),
        SyntaxTerm::AlgebraicVariable {
            name: name.to_string().into(),
            algebraic_type: application.clone(),
            binder_index: 0,
        },
    )]);
    let body = substitute_click_proposition(body, &substitutions).map_err(ClickError::new)?;
    let result = validate_algebraic_proposition(
        &body,
        variables,
        click_functions,
        predicates,
        definitions,
        context,
    );
    variables.end(scope);
    result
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

fn expression_is_untyped_integer_literal(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::IntegerLiteral(_) => true,
        SyntaxTerm::Negate(inner) => expression_is_untyped_integer_literal(inner),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            expression_is_untyped_integer_literal(left)
                && expression_is_untyped_integer_literal(right)
        }
        _ => false,
    }
}

/// Preserve an Integer result carrier when an algebraic match is nested inside
/// another algebraic match.  `validate_algebraic_expression` deliberately
/// returns only algebraic result types, so a successful Integer match would
/// otherwise fall through to the C scalar inference path at its parent.
///
/// This is intentionally limited to the already validated match shape: every
/// non-literal arm must be an Integer binding (or another Integer-valued
/// nested match), while literal arms remain contextual and neutral.
fn expression_is_integer_match_result(
    expression: &SyntaxTerm,
    variables: &mut AlgebraicVariables,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<bool, ClickError> {
    match expression {
        SyntaxTerm::Negate(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => expression_is_integer_match_result(
            inner,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        ),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => Ok(expression_is_integer_match_result(
            left,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        )? || expression_is_integer_match_result(
            right,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        )?),
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            let Some(algebraic_type) = validate_algebraic_expression(
                scrutinee,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?
            else {
                return Ok(false);
            };
            let Some(definition) = definitions.get(algebraic_type.name.as_str()) else {
                return Ok(false);
            };
            let variants: BTreeMap<_, _> = definition
                .variants()
                .iter()
                .map(|variant| (variant.name(), variant))
                .collect();
            crate::instrumentation::record_deterministic_work(variants.len());
            let mut has_integer_arm = false;
            for arm in arms {
                crate::instrumentation::record_deterministic_work(1);
                let Some(variant) = variants.get(arm.variant.as_str()) else {
                    return Ok(false);
                };
                let mut algebraic_bindings = BTreeMap::new();
                let mut integer_bindings = BinderSet::new();
                for (binding_index, (binding, field)) in
                    arm.bindings.iter().zip(variant.fields()).enumerate()
                {
                    match instantiate_field_type(definition, &algebraic_type, field)? {
                        ClickType::Resource => {
                            return Err(ClickError::new("Resource is not an algebraic field type"));
                        }
                        ClickType::Program(_) | ClickType::CObjectPointer { .. } => {}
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
                    || expression_is_integer_match_result(
                        &arm_body,
                        variables,
                        click_functions,
                        predicates,
                        definitions,
                        context,
                    )?;
                if integer_arm {
                    has_integer_arm = true;
                } else if !expression_is_untyped_integer_literal(&arm_body) {
                    return Ok(false);
                }
            }
            Ok(has_integer_arm)
        }
        _ => Ok(false),
    }
}

fn validate_algebraic_expression(
    mut expression: &SyntaxTerm,
    variables: &mut AlgebraicVariables,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<Option<AlgebraicTypeApplication>, ClickError> {
    if is_deep_literal_add(expression) {
        return Ok(None);
    }
    // Integer aliases do not introduce an algebraic scope, so their bodies
    // can be validated as one iterative chain. This keeps deep generated
    // alias sequences off the call stack while retaining value-before-body
    // validation and the existing type error for an algebraic initializer.
    loop {
        let SyntaxTerm::Let {
            name,
            click_type: Some(ClickType::Integer),
            value,
            body,
        } = expression
        else {
            return validate_algebraic_expression_node(
                expression,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            );
        };
        let value_type = validate_algebraic_expression(
            value,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        )?;
        if let Some(actual) = value_type {
            return Err(ClickError::new(format!(
                "let binding `{name}` expects Integer, got {} in {context}",
                describe_click_type(&ClickType::Algebraic(actual))
            )));
        }
        expression = body;
    }
}

fn validate_algebraic_expression_node(
    expression: &SyntaxTerm,
    variables: &mut AlgebraicVariables,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<Option<AlgebraicTypeApplication>, ClickError> {
    if let Some(reduced) = lambdas::reduce_head(expression).map_err(ClickError::new)? {
        if let SyntaxTerm::Let { value, .. } = expression {
            validate_algebraic_expression(
                value,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
        }
        return validate_algebraic_expression(
            &reduced,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        );
    }
    match expression {
        SyntaxTerm::IntegerContext(value) => validate_algebraic_expression(
            value,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        ),

        SyntaxTerm::Proposition(proposition) => {
            validate_algebraic_proposition(
                proposition,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            Ok(None)
        }
        SyntaxTerm::Resource(_) => Ok(None),
        SyntaxTerm::MethodCall { method, .. } => Err(ClickError::new(format!(
            "{context}: the method `{method}` was not resolved by its receiver's type"
        ))),
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. } => Ok(None),
        SyntaxTerm::Lambda {
            parameters, body, ..
        } => {
            let scope = variables.scope();
            for (name, ty) in parameters {
                variables.bind(name, ty.clone());
            }
            let checked = validate_algebraic_expression(
                body,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            );
            variables.end(scope);
            checked?;
            Ok(None)
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            let Some(ClickType::Function { .. }) =
                variables.argument_type(function, click_functions, context)?
            else {
                return Err(ClickError::new(
                    "application expects a specification lambda value",
                ));
            };
            for argument in arguments {
                validate_algebraic_expression(
                    argument,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                )?;
            }
            Ok(None)
        }

        SyntaxTerm::IntegerLiteral(_) => Ok(None),
        SyntaxTerm::Negate(inner) => validate_algebraic_expression(
            inner,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        ),
        SyntaxTerm::ResourceField(access) => Ok(match &access.click_type {
            Some(ClickType::Algebraic(ty)) => Some(ty.clone()),
            _ => None,
        }),
        SyntaxTerm::AlgebraicVariable { algebraic_type, .. } => {
            validate_type_application(algebraic_type, definitions, context)?;
            Ok(Some(algebraic_type.clone()))
        }
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => {
            let definition = definitions
                .get(algebraic_type.name.as_str())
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
                let actual_algebraic = validate_algebraic_expression(
                    argument,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                )?;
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
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        None,
                    ) if crate::surface::lowering::argument_is_null_pointer_constant(
                        argument, *expected,
                    ) => {}
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(actual),
                    ) => {
                        return Err(ClickError::new(format!(
                            "constructor `{}::{variant}` argument {index} expects {}, got {} in {context}",
                            definition.name(),
                            describe_interface_type(*expected),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        None,
                    ) => {
                        // A C field takes a C value, not a mathematical
                        // Integer.
                        if !is_integer_literal(argument)
                            && variables.argument_type(argument, click_functions, context)?
                                == Some(ClickType::Integer)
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
                        if let ClickType::CObjectPointer { struct_name, .. } = field_type
                            && let Some(actual) =
                                variables.argument_type(argument, click_functions, context)?
                            && actual.interface_type().is_some()
                            && !matches!(&actual, ClickType::CObjectPointer { struct_name: actual_name, .. } if actual_name == struct_name)
                        {
                            return Err(ClickError::new(format!(
                                "constructor `{}::{variant}` argument {index} expects {}, got {} in {context}",
                                definition.name(),
                                describe_click_type(field_type),
                                describe_click_type(&actual)
                            )));
                        }
                        // A scalar field takes an argument that converts to
                        // it exactly; a literal is checked against the field's
                        // range where it is lowered.
                        if let Some(actual) = infer_contract_expression_type(
                            argument,
                            variables,
                            click_functions,
                            context,
                        )? && !(if type_is_arithmetic(actual) && type_is_arithmetic(*expected) {
                            matches!(argument, SyntaxTerm::IntegerLiteral(_))
                                || matches!(argument, SyntaxTerm::Negate(inner)
                                    if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)))
                                || implicitly_converts(actual, *expected)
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
            let Some(algebraic_type) = validate_algebraic_expression(
                scrutinee,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?
            else {
                return Err(ClickError::new(format!(
                    "`match` scrutinee must be an algebraic datatype value in {context}"
                )));
            };
            let definition = definitions[algebraic_type.name.as_str()];
            if definition.is_primitive() {
                return Err(ClickError::new(format!(
                    "`match` needs a datatype; `{}` is a Click library primitive type with no constructors, in {context}",
                    definition.name()
                )));
            }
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
                    match instantiate_field_type(definition, &algebraic_type, field)? {
                        ClickType::Resource => {
                            return Err(ClickError::new("Resource is not an algebraic field type"));
                        }
                        ClickType::Proposition | ClickType::Function { .. } => {
                            return Err(ClickError::new(
                                "specification function fields are not supported",
                            ));
                        }
                        ClickType::Parameter(_) => {}
                        field_type @ (ClickType::Program(_) | ClickType::CObjectPointer { .. }) => {
                            variables.bind(binding, field_type);
                        }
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
                    }
                }
                let arm_body = substitute_contract_expression(&arm.body, &algebraic_bindings)
                    .map_err(ClickError::new)?;
                let algebraic_arm_type = validate_algebraic_expression(
                    &arm_body,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                )?;
                let arm_type = match algebraic_arm_type {
                    Some(application) => Some(ClickType::Algebraic(application)),
                    None => {
                        if expression_is_integer_binding(&arm_body, &integer_bindings)
                            || expression_is_integer_match_result(
                                &arm_body,
                                variables,
                                click_functions,
                                predicates,
                                definitions,
                                context,
                            )?
                        {
                            Some(ClickType::Integer)
                        } else if expression_is_untyped_integer_literal(&arm_body) {
                            // Numeric syntax remains untyped until the
                            // surrounding match supplies its result carrier.
                            // Integer-returning functions perform that
                            // contextual check after this algebraic pass.
                            None
                        } else {
                            infer_contract_expression_type(
                                &arm_body,
                                variables,
                                click_functions,
                                context,
                            )?
                            .map(ClickType::Program)
                        }
                    }
                };
                variables.end(scope);
                if let (Some(expected), Some(actual)) = (&result_type, &arm_type) {
                    let compatible = match (expected, actual) {
                        (
                            ClickType::Program(expected)
                            | ClickType::CObjectPointer {
                                interface_type: expected,
                                ..
                            },
                            ClickType::Program(actual),
                        ) => click_types_compatible(*actual, *expected),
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
            Ok(match result_type {
                Some(ClickType::Algebraic(application)) => Some(application),
                _ => None,
            })
        }
        SyntaxTerm::SequenceLiteral(elements) => {
            for element in elements {
                validate_algebraic_expression(
                    element,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                )?;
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
            validate_algebraic_expression(
                left,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            validate_algebraic_expression(
                right,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            Ok(None)
        }
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => validate_algebraic_expression(
            inner,
            variables,
            click_functions,
            predicates,
            definitions,
            context,
        ),
        SyntaxTerm::BitwiseNot(inner) => {
            validate_algebraic_expression(
                inner,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            Ok(None)
        }
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            validate_algebraic_proposition(
                condition,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            let then_type = validate_algebraic_expression(
                then_branch,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            let else_type = validate_algebraic_expression(
                else_branch,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            match (then_type, else_type) {
                (None, None) => Ok(None),
                (Some(then_type), Some(else_type)) if then_type == else_type => Ok(Some(then_type)),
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
            validate_algebraic_expression(
                start,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            validate_algebraic_expression(
                end,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            validate_algebraic_expression(
                initial,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
            let scope = variables.scope();
            variables.insert(accumulator, InterfaceType::Int32);
            variables.insert(item, InterfaceType::Int32);
            let result = validate_algebraic_expression(
                body,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            );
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
            let value_type = validate_algebraic_expression(
                value,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?;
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
                return validate_algebraic_expression(
                    body,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                );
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
            validate_algebraic_expression(
                &substituted,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )
        }
        SyntaxTerm::Call { name, arguments } if is_integer_truncation(name) => {
            let (left, right) =
                integer_truncation_arguments(name, arguments).map_err(ClickError::new)?;
            for argument in [left, right] {
                if validate_algebraic_expression(
                    argument,
                    variables,
                    click_functions,
                    predicates,
                    definitions,
                    context,
                )?
                .is_some()
                {
                    return Err(ClickError::new(format!(
                        "{name} expects mathematical Integer arguments in {context}"
                    )));
                }
            }
            Ok(None)
        }
        SyntaxTerm::Call { name, arguments } if integer_conversion_target(name).is_some() => {
            let argument = integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
            // Reverse conversions give their argument mathematical Integer
            // context. Do not infer a C width for a large contextual numeral;
            // the Integer validator and kernel check its type and range.
            if validate_algebraic_expression(
                argument,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?
            .is_some()
            {
                return Err(ClickError::new(format!(
                    "{name} expects a mathematical Integer, not an algebraic value in {context}"
                )));
            }
            Ok(None)
        }
        SyntaxTerm::Call { name, arguments } if name == "to_nat" => {
            let argument = integer_conversion_argument(name, arguments).map_err(ClickError::new)?;
            super::type_validation::validate_to_nat_argument_type(
                argument,
                variables,
                click_functions,
                context,
            )?;
            Ok(Some(AlgebraicTypeApplication::concrete("Nat")))
        }
        SyntaxTerm::Call { name, arguments } => {
            let function = click_functions.get(name);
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
                        if let Some(actual) = validate_algebraic_expression(
                            argument,
                            variables,
                            click_functions,
                            predicates,
                            definitions,
                            context,
                        )? {
                            return Err(ClickError::new(format!(
                                "function `{name}` argument {index} expects Integer, got algebraic {} in {context}",
                                describe_click_type(&ClickType::Algebraic(actual))
                            )));
                        }
                        if !is_integer_literal(argument)
                            && let Some(ClickType::Program(actual)) =
                                variables.argument_type(argument, click_functions, context)?
                        {
                            return Err(ClickError::new(format!(
                                "function `{name}` argument {index} expects Integer, got {} in {context}; convert it with `to_integer(...)`",
                                describe_interface_type(actual)
                            )));
                        }
                        return Ok(Some(ClickType::Integer));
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
                                    match variables.argument_type(leaf, click_functions, context)? {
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
                    let algebraic = validate_algebraic_expression(
                        argument,
                        variables,
                        click_functions,
                        predicates,
                        definitions,
                        context,
                    )?;
                    Ok(match algebraic {
                        Some(application) => Some(ClickType::Algebraic(application)),
                        None => variables.argument_type(argument, click_functions, context)?,
                    })
                })
                .collect::<Result<Vec<_>, ClickError>>()?;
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
                            .map(|parameter| parameter.click_type().clone()),
                        actual_types.clone(),
                    )
                    .map_err(ClickError::new)
                })
                .transpose()?;
            for (index, actual) in actual_types.into_iter().enumerate() {
                let Some(expected) = function.and_then(|function| function.parameters.get(index))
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
                match (&expected, actual) {
                    (expected @ ClickType::Function { .. }, Some(actual))
                        if expected == &actual => {}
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
                    // The C null pointer constant types as any pointer
                    // parameter, in a pure function exactly as in a resource
                    // argument.
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        _,
                    ) if arguments.get(index).is_some_and(|argument| {
                        crate::surface::lowering::argument_is_null_pointer_constant(
                            argument, *expected,
                        )
                    }) => {}
                    (ClickType::Integer, Some(ClickType::Integer)) => {}
                    (ClickType::Integer, _) => {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects Integer in {context}"
                        )));
                    }
                    (ClickType::Algebraic(expected), Some(ClickType::Algebraic(actual)))
                        if expected == &actual => {}
                    (ClickType::Algebraic(expected), Some(ClickType::Algebraic(actual))) => {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects {}, got {} in {context}",
                            describe_click_type(&ClickType::Algebraic(expected.clone())),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (ClickType::Algebraic(expected), _) => {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects {}, got a C value in {context}",
                            describe_click_type(&ClickType::Algebraic(expected.clone()))
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(ClickType::Algebraic(actual)),
                    ) => {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects {}, got {} in {context}",
                            describe_interface_type(*expected),
                            describe_click_type(&ClickType::Algebraic(actual))
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        _,
                    ) if arguments
                        .get(index)
                        .and_then(|argument| literal_fits(argument, *expected))
                        == Some(true) => {}
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        _,
                    ) if arguments
                        .get(index)
                        .and_then(|argument| literal_fits(argument, *expected))
                        == Some(false) =>
                    {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index}: `{}` is not a value of {} in {context}; a conversion that can change the value is written, as in `({}) ...`",
                            crate::surface::diagnostics::describe_contract_expression(
                                &arguments[index]
                            ),
                            describe_interface_type(*expected),
                            describe_interface_type(*expected)
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(ClickType::Integer),
                    ) => {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects {}, got Integer in {context}",
                            describe_interface_type(*expected),
                        )));
                    }
                    (
                        ClickType::Program(expected)
                        | ClickType::CObjectPointer {
                            interface_type: expected,
                            ..
                        },
                        Some(ClickType::Program(actual)),
                    ) if !click_types_compatible(actual, *expected) => {
                        return Err(ClickError::new(format!(
                            "function `{name}` argument {index} expects {}, got {} in {context}{}",
                            describe_interface_type(*expected),
                            describe_interface_type(actual),
                            written_conversion_hint(actual, *expected)
                        )));
                    }
                    (ClickType::Program(_) | ClickType::CObjectPointer { .. }, _) => {}
                }
            }
            let return_type = function
                .map(|function| {
                    substitution
                        .as_ref()
                        .map(|substitution| {
                            generics::instantiate_click_type(&function.return_type, substitution)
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
                ClickType::Proposition | ClickType::Function { .. } | ClickType::Parameter(_) => {
                    None
                }
                ClickType::Algebraic(application) => Some(application),
                ClickType::Program(_) | ClickType::CObjectPointer { .. } => None,
                ClickType::Integer => None,
            }))
        }
        // A C name of a Rust enum's type holds that enum's value.
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramBinding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => Ok(variables.get(name).and_then(|interface_type| {
            AlgebraicTypeApplication::of_enum_interface_type(*interface_type)
        })),
        // So does `*r` for a reference `r` to one.
        SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer))
            if matches!(pointer.as_ref(), ProgramExpression::Variable(name)
                if matches!(name.named().and_then(|name| variables.get(name)), Some(InterfaceType::ParameterPointer(_)))) =>
        {
            let ProgramExpression::Variable(name) = pointer.as_ref() else {
                unreachable!()
            };
            let Some(InterfaceType::ParameterPointer(enum_type)) =
                name.named().and_then(|name| variables.get(name))
            else {
                unreachable!()
            };
            Ok(AlgebraicTypeApplication::of_enum_interface_type(
                InterfaceType::Parameter(*enum_type),
            ))
        }
        SyntaxTerm::QualifiedC { .. }
        | SyntaxTerm::CUnary { .. }
        | SyntaxTerm::MemoryLoad { .. }
        | SyntaxTerm::ProgramExpression(_)
        | SyntaxTerm::ArrayIndex { .. }
        | SyntaxTerm::Field { .. }
        | SyntaxTerm::ResourceCount(_)
        | SyntaxTerm::ResourceWildcard => Ok(None),
    }
}

/// Whether one of two types is Integer and the other a C integer.
fn integer_with_program_integer(left: &ClickType, right: &ClickType) -> bool {
    let c_integer = |click_type: &ClickType| matches!(click_type, ClickType::Program(interface_type) if crate::languages::c::syntax::is_integer_type(*interface_type));
    (*left == ClickType::Integer && c_integer(right))
        || (*right == ClickType::Integer && c_integer(left))
}

fn generic_click_types_compatible(actual: &ClickType, expected: &ClickType) -> bool {
    match (actual, expected) {
        (
            ClickType::Program(actual)
            | ClickType::CObjectPointer {
                interface_type: actual,
                ..
            },
            ClickType::Program(expected)
            | ClickType::CObjectPointer {
                interface_type: expected,
                ..
            },
        ) => click_types_compatible(*actual, *expected),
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

/// Keep algebraic match bindings available to condition checking. The
/// ordinary checker still checks C comparisons and their carrier rules.
fn validate_scalar_return_condition(
    condition: &SyntaxProposition,
    types: &mut ScopedTypes,
    click_functions: &BinderMap<ClickFunctionType>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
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
                        infer_generic_expression_type(
                            operand,
                            types,
                            click_functions,
                            definitions,
                            context
                        )?,
                        Some(ClickType::Algebraic(_) | ClickType::Parameter(_))
                    );
                }
                if algebraic {
                    validate_generic_proposition_types(
                        condition,
                        types,
                        click_functions,
                        &BTreeMap::new(),
                        definitions,
                        context,
                    )?;
                } else {
                    validate_theorem_proposition_expression_types(
                        condition,
                        &types.program_value_types,
                        &types.integers,
                        click_functions,
                        context,
                    )?;
                }
            }
            _ => validate_theorem_proposition_expression_types(
                condition,
                &types.program_value_types,
                &types.integers,
                click_functions,
                context,
            )?,
        }
    }
    Ok(())
}

/// Check every return leaf against the declared scalar result type. Expected
/// types flow through branches so null and Integer numerals stay contextual.
/// Bool retains its strict rule, rather than accepting an implicit truth test.
fn require_scalar_return_value(
    mut expression: &SyntaxTerm,
    expected: &ClickType,
    types: &mut ScopedTypes,
    click_functions: &BinderMap<ClickFunctionType>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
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
                click_functions,
                context,
                click_type == &Some(ClickType::Integer),
            )?;
            if matches!(inferred, SpecValueType::Function(_)) {
                let reduced = crate::surface::lowering::substitute_contract_expression(
                    body,
                    &BTreeMap::from([(name.clone(), value.as_ref().clone())]),
                )
                .map_err(ClickError::new)?;
                return require_scalar_return_value(
                    &reduced,
                    expected,
                    types,
                    click_functions,
                    definitions,
                    context,
                );
            }
            let value_type = match inferred {
                SpecValueType::Scalar(Some(ty)) => Some(ClickType::Program(ty)),
                SpecValueType::Integer => Some(ClickType::Integer),
                SpecValueType::Algebraic(application) => Some(ClickType::Algebraic(application)),
                _ => infer_generic_expression_type(
                    value,
                    types,
                    click_functions,
                    definitions,
                    context,
                )?,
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
        require_scalar_return_leaf(
            expression,
            expected,
            types,
            click_functions,
            definitions,
            context,
        )
    })();
    types.end(scope);
    checked
}

fn require_scalar_return_leaf(
    expression: &SyntaxTerm,
    expected: &ClickType,
    types: &mut ScopedTypes,
    click_functions: &BinderMap<ClickFunctionType>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => {
            validate_scalar_return_condition(
                condition,
                types,
                click_functions,
                definitions,
                context,
            )?;
            require_scalar_return_value(
                then_branch,
                expected,
                types,
                click_functions,
                definitions,
                context,
            )?;
            require_scalar_return_value(
                else_branch,
                expected,
                types,
                click_functions,
                definitions,
                context,
            )
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            let scrutinee_type = infer_generic_expression_type(
                scrutinee,
                types,
                click_functions,
                definitions,
                context,
            )?;
            for arm in arms {
                let fields = match &scrutinee_type {
                    Some(ClickType::Algebraic(application)) => definitions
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
                let checked = require_scalar_return_value(
                    &arm_body,
                    expected,
                    types,
                    click_functions,
                    definitions,
                    context,
                );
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
            require_scalar_return_value(
                left,
                expected,
                types,
                click_functions,
                definitions,
                context,
            )?;
            require_scalar_return_value(
                right,
                expected,
                types,
                click_functions,
                definitions,
                context,
            )
        }
        SyntaxTerm::Negate(inner) if expected == &ClickType::Integer => {
            require_scalar_return_value(
                inner,
                expected,
                types,
                click_functions,
                definitions,
                context,
            )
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
                click_functions,
                context,
                expected == &ClickType::Integer,
            )?;
            require_scalar_return_value(
                initial,
                &accumulator_type,
                types,
                click_functions,
                definitions,
                context,
            )?;
            let scope = types.scope();
            types.bind(accumulator, Some(accumulator_type.clone()));
            types.bind(item, Some(item_type));
            let checked = require_scalar_return_value(
                body,
                &accumulator_type,
                types,
                click_functions,
                definitions,
                context,
            );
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
                click_functions,
                context,
                expected == &ClickType::Integer,
            )?;
            let compatible = match (&actual, expected) {
                (SpecValueType::Integer, ClickType::Integer) => true,
                (SpecValueType::Scalar(Some(actual)), ClickType::Program(InterfaceType::Bool)) => {
                    *actual == InterfaceType::Bool
                }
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
                        click_functions,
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
                infer_generic_expression_type(value, types, click_functions, definitions, context)?
            } else {
                None
            };
            if let Some(actual_type) = &actual_type
                && generic_click_types_compatible(actual_type, expected)
                && (expected != &ClickType::Program(InterfaceType::Bool) || actual_type == expected)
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

fn infer_generic_expression_type(
    expression: &SyntaxTerm,
    variables: &mut ScopedTypes,
    click_functions: &BinderMap<ClickFunctionType>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<Option<ClickType>, ClickError> {
    if let Some(id) = expression.generated_binder() {
        return Ok(variables.get(&id).cloned());
    }

    if let Some(reduced) = lambdas::reduce_head(expression).map_err(ClickError::new)? {
        if let SyntaxTerm::Let { value, .. } = expression {
            infer_generic_expression_type(value, variables, click_functions, definitions, context)?;
        }
        return infer_generic_expression_type(
            &reduced,
            variables,
            click_functions,
            definitions,
            context,
        );
    }
    if let Some(cast_type) = generics::explicit_cast_click_type(expression) {
        return Ok(Some(cast_type));
    }
    match expression {
        SyntaxTerm::IntegerContext(_) => Ok(Some(ClickType::Integer)),

        SyntaxTerm::Proposition(_) => {
            infer_scoped_spec_value_type(
                expression,
                &variables.program_value_types,
                &variables.integers,
                click_functions,
                context,
                false,
            )?;
            Ok(Some(ClickType::Proposition))
        }
        SyntaxTerm::Resource(_) => Ok(Some(ClickType::Resource)),
        SyntaxTerm::RegionResult(_)
        | SyntaxTerm::RegionAllocation(_)
        | SyntaxTerm::RegionParameter { .. }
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
            let checked = require_scalar_return_value(
                body,
                result,
                variables,
                click_functions,
                definitions,
                context,
            );
            variables.end(scope);
            checked?;
            Ok(Some(lambdas::signature(parameters, result)))
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => {
            let Some(ClickType::Function { parameters, result }) = infer_generic_expression_type(
                function,
                variables,
                click_functions,
                definitions,
                context,
            )?
            else {
                return Err(ClickError::new(
                    "application expects a specification lambda value",
                ));
            };
            if parameters.len() != arguments.len() {
                return Err(ClickError::new(format!(
                    "lambda expects {} arguments, got {}",
                    parameters.len(),
                    arguments.len()
                )));
            }
            for (expected, argument) in parameters.iter().zip(arguments) {
                require_scalar_return_value(
                    argument,
                    expected,
                    variables,
                    click_functions,
                    definitions,
                    context,
                )?;
            }
            Ok(Some(*result))
        }

        SyntaxTerm::IntegerLiteral(_) => Ok(generics::default_numeral_click_type(expression)),
        SyntaxTerm::Negate(inner) => {
            infer_generic_expression_type(inner, variables, click_functions, definitions, context)
        }
        SyntaxTerm::ResourceField(access) => Ok(access.click_type.clone()),
        SyntaxTerm::AlgebraicVariable { algebraic_type, .. } => {
            Ok(Some(ClickType::Algebraic(algebraic_type.clone())))
        }
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => {
            let definition = definitions[algebraic_type.name.as_str()];
            let variant = definition
                .variants()
                .iter()
                .find(|candidate| candidate.name() == variant)
                .expect("constructors were validated before generic inference");
            for (index, (argument, field)) in arguments.iter().zip(variant.fields()).enumerate() {
                let expected = instantiate_field_type(definition, algebraic_type, field)?;
                if let Some(expected) = expected.interface_type()
                    && crate::surface::lowering::argument_is_null_pointer_constant(
                        argument, expected,
                    )
                {
                    continue;
                }
                let actual = infer_generic_expression_type(
                    argument,
                    variables,
                    click_functions,
                    definitions,
                    context,
                )?;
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
            click_functions,
            context,
        )
        .map(|interface_type| interface_type.map(ClickType::Program)),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => infer_generic_expression_type(inner, variables, click_functions, definitions, context),
        SyntaxTerm::BitwiseNot(inner) => {
            let actual = infer_generic_expression_type(
                inner,
                variables,
                click_functions,
                definitions,
                context,
            )?;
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
            let Some(ClickType::Algebraic(application)) = infer_generic_expression_type(
                scrutinee,
                variables,
                click_functions,
                definitions,
                context,
            )?
            else {
                return Ok(None);
            };
            let definition = definitions[application.name.as_str()];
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
                let actual = infer_generic_expression_type(
                    &arm.body,
                    variables,
                    click_functions,
                    definitions,
                    context,
                );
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
            validate_generic_proposition_types(
                condition,
                variables,
                click_functions,
                &BTreeMap::new(),
                definitions,
                context,
            )?;
            let then_type = infer_generic_expression_type(
                then_branch,
                variables,
                click_functions,
                definitions,
                context,
            )?;
            let else_type = infer_generic_expression_type(
                else_branch,
                variables,
                click_functions,
                definitions,
                context,
            )?;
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
            let value_type = infer_generic_expression_type(
                value,
                variables,
                click_functions,
                definitions,
                context,
            )?;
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
            let body_type = infer_generic_expression_type(
                body,
                variables,
                click_functions,
                definitions,
                context,
            );
            variables.end(scope);
            body_type
        }
        SyntaxTerm::Call { name, arguments } => {
            let Some(function) = click_functions.get(name) else {
                return Ok(None);
            };
            let actual_types = arguments
                .iter()
                .map(|argument| {
                    infer_generic_expression_type(
                        argument,
                        variables,
                        click_functions,
                        definitions,
                        context,
                    )
                })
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
                            .map(|parameter| parameter.click_type().clone()),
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
            let left_type = infer_generic_expression_type(
                left,
                variables,
                click_functions,
                definitions,
                context,
            )?;
            let right_type = infer_generic_expression_type(
                right,
                variables,
                click_functions,
                definitions,
                context,
            )?;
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
                            || matches!(click_type, ClickType::Program(interface_type) if crate::languages::c::syntax::is_integer_type(*interface_type))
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
                click_functions,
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

fn validate_generic_proposition_types(
    proposition: &SyntaxProposition,
    variables: &mut ScopedTypes,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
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
            proposition => validate_generic_proposition_types_one(
                proposition,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )?,
        }
    }
    Ok(())
}

#[inline(never)]
fn validate_generic_proposition_types_one(
    proposition: &SyntaxProposition,
    variables: &mut ScopedTypes,
    click_functions: &BinderMap<ClickFunctionType>,
    predicates: &BTreeMap<&str, &PredicateDefinition>,
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    match proposition {
        SyntaxProposition::Value(expression) => {
            let actual = infer_generic_expression_type(
                expression,
                variables,
                click_functions,
                definitions,
                context,
            )?;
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
            let left = infer_generic_expression_type(
                left,
                variables,
                click_functions,
                definitions,
                context,
            )?;
            let right = infer_generic_expression_type(
                right,
                variables,
                click_functions,
                definitions,
                context,
            )?;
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
            ) && left
                .iter()
                .chain(right.iter())
                .any(|click_type| !matches!(click_type, ClickType::Program(_) | ClickType::Integer))
            {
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
                .map(|argument| {
                    infer_generic_expression_type(
                        argument,
                        variables,
                        click_functions,
                        definitions,
                        context,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            if !predicate.type_parameters().is_empty() {
                generics::infer_type_substitution(
                    "predicate",
                    name,
                    predicate.type_parameters(),
                    predicate
                        .parameters()
                        .iter()
                        .map(|parameter| parameter.click_type().clone()),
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
            let _ = infer_generic_expression_type(
                expression,
                variables,
                click_functions,
                definitions,
                context,
            )?;
            Ok(())
        }
        SyntaxProposition::RangeAll { body, .. } | SyntaxProposition::RangeAny { body, .. } => {
            validate_generic_proposition_types(
                body,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            )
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
            let result = validate_generic_proposition_types(
                body,
                variables,
                click_functions,
                predicates,
                definitions,
                context,
            );
            variables.end(scope);
            result
        }
        SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Loadable { .. } => Ok(()),
    }
}

pub(in crate::surface) fn instantiate_field_type(
    definition: &AlgebraicTypeDefinition,
    application: &AlgebraicTypeApplication,
    field: &AlgebraicFieldType,
) -> Result<ClickType, ClickError> {
    match field {
        AlgebraicFieldType::Integer => Ok(ClickType::Integer),
        AlgebraicFieldType::C {
            interface_type,
            struct_name: Some(struct_name),
            ..
        } => Ok(ClickType::CObjectPointer {
            interface_type: *interface_type,
            struct_name: struct_name.clone(),
        }),
        AlgebraicFieldType::C { interface_type, .. } => Ok(ClickType::Program(*interface_type)),
        AlgebraicFieldType::Parameter(name) => definition
            .type_parameters()
            .iter()
            .position(|parameter| parameter == name)
            .and_then(|index| application.arguments.get(index))
            .cloned()
            .ok_or_else(|| ClickError::new(format!("unresolved type parameter `{name}`"))),
        AlgebraicFieldType::ParameterPointer(name) => {
            let element = definition
                .type_parameters()
                .iter()
                .position(|parameter| parameter == name)
                .and_then(|index| application.arguments.get(index))
                .ok_or_else(|| ClickError::new(format!("unresolved type parameter `{name}`")))?;
            // In a generic declaration the parameter is still rigid: the field
            // is the generic pointer a `T*` parameter has.
            if let ClickType::Parameter(parameter) = element {
                return Ok(ClickType::Program(InterfaceType::ParameterPointer(
                    crate::kernel::TypeParameterName::intern(parameter),
                )));
            }
            element
                .interface_type()
                .and_then(|ty| ty.pointer_type())
                .map(ClickType::Program)
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "`{name}*` needs `{name}` to be a C scalar type; `{}` is not",
                        crate::surface::validation::describe_click_type(element)
                    ))
                })
        }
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
    definitions: &BTreeMap<&str, &AlgebraicTypeDefinition>,
    context: &str,
) -> Result<(), ClickError> {
    let definition = definitions.get(application.name.as_str()).ok_or_else(|| {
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
            | ClickType::CObjectPointer { interface_type, .. }
                if algebraic_field_c_type_supported(*interface_type) => {}
            ClickType::Integer => {}
            ClickType::Program(interface_type)
            | ClickType::CObjectPointer { interface_type, .. } => {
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
fn written_conversion_hint(actual: InterfaceType, expected: InterfaceType) -> String {
    if type_is_arithmetic(actual) && type_is_arithmetic(expected) {
        format!(
            "; a conversion that can change the value is written, as in `({}) ...`",
            describe_interface_type(expected)
        )
    } else {
        String::new()
    }
}
