use super::*;
use crate::kernel::AlgebraicValueType;

pub(super) type TypeSubstitution = BTreeMap<String, ClickType>;

/// Generic arguments describe logical values. A source signature retains
/// C rank and plain char, but neither survives projection to a Click value.
/// Normalize at the binder, including when a whole application supplies T.
pub(super) fn normalize_argument(ty: &mut ClickType) {
    match ty {
        ClickType::Program(program) => {
            *program = program.map_leaf(|leaf| match leaf {
                InterfaceType::Char(plain) => plain.byte_type(),
                leaf => leaf.erase_long_rank(),
            });
        }
        ClickType::Algebraic(app) => app.arguments.iter_mut().for_each(normalize_argument),
        ClickType::Function { parameters, result } => {
            parameters.iter_mut().for_each(normalize_argument);
            normalize_argument(result);
        }
        _ => {}
    }
}

/// A logical parameter can occur both inside a datatype and on its own.
/// Infer the same application in either position, as for an explicit type
/// argument. A pointer's element must instead keep its program carrier.
fn logical_application(ty: &ClickType) -> Option<ClickType> {
    let ClickType::Program(ty) = ty else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(1);
    AlgebraicTypeApplication::of_enum_interface_type(*ty).map(ClickType::Algebraic)
}

fn bind_type_argument(
    name: &str,
    mut actual: ClickType,
    substitution: &mut TypeSubstitution,
) -> Result<(), String> {
    normalize_argument(&mut actual);
    if let Some(previous) = substitution.get(name) {
        // While checking the declaration, a written T is still lexical,
        // but the pointee in T* already has a program carrier. Once the
        // theorem is instantiated, both positions use the carrier.
        let same = match (previous, &actual) {
            (
                ClickType::Parameter(binder),
                ClickType::Program(InterfaceType::Parameter(element)),
            )
            | (
                ClickType::Program(InterfaceType::Parameter(element)),
                ClickType::Parameter(binder),
            ) => element.is_type_parameter() && element.name() == binder,
            _ => previous == &actual,
        };
        if !same {
            return Err(format!(
                "type parameter `{name}` is both {} and {}",
                validation::describe_click_type(previous),
                validation::describe_click_type(&actual)
            ));
        }
    } else {
        substitution.insert(name.to_owned(), actual);
    }
    Ok(())
}

/// Check a package at its formation site. Only type arguments reached
/// through stored fields need the bound. The declaration compiler already
/// solved recursive uses, so there is no walk through datatype definitions.
pub(super) fn check_packable(
    ty: &ClickType,
    datatypes: &crate::kernel::DatatypeDeclarations,
    allowed: &TypeBounds,
) -> Result<(), String> {
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match ty {
            ClickType::Parameter(name)
            | ClickType::Algebraic(AlgebraicTypeApplication {
                rigid: true, name, ..
            }) => {
                if !allowed.get(name).is_some_and(|set| {
                    set.contains("Packable") || set.contains("uintn") || set.contains("intn")
                }) {
                    return Err(format!(
                        "packing an arbitrary `{name}` requires the bound `{name}: Packable`"
                    ));
                }
            }
            ClickType::Program(InterfaceType::Parameter(parameter)) => {
                let ty =
                    click_type_from_algebraic_value_type(&parameter.algebraic_type().value_type());
                check_packable(&ty, datatypes, allowed)?;
            }
            ClickType::Algebraic(app) => {
                for &i in datatypes.packable_parameters(&app.name, app.arguments.len())? {
                    pending.push(&app.arguments[i]);
                }
            }
            _ => check_packable_leaf(ty)?,
        }
    }
    Ok(())
}

fn check_packable_leaf(ty: &ClickType) -> Result<(), String> {
    match ty {
        ClickType::Parameter(_) | ClickType::Algebraic(_) | ClickType::Integer => Ok(()),
        ClickType::Program(program) if program.to_kernel_type().is_model_value() => Ok(()),
        _ => Err(format!(
            "type `{}` is not Packable",
            validation::describe_click_type(ty)
        )),
    }
}

/// A lexical parameter may itself forward a bound. Neither its source
/// spelling nor a proof about its type value supplies that evidence.
fn check_native(ty: &ClickType, allowed: Option<&TypeBounds>, family: &str) -> Result<(), String> {
    use InterfaceType as I;
    let unsigned = family == "uintn";
    if let Some(name) = forwarded_parameter(ty) {
        if allowed.is_some_and(|bounds| !bounds.get(name).is_some_and(|set| set.contains(family))) {
            let description = if unsigned { "an unsigned" } else { "a signed" };
            return Err(format!(
                "using `{name}` as {description} integer requires the bound `{name}: {family}`"
            ));
        }
        return Ok(());
    }
    if matches!(
        (family, ty),
        (
            "uintn",
            ClickType::Program(I::UInt8 | I::UInt16 | I::UInt32 | I::UInt64(_) | I::UInt128)
        ) | (
            "intn",
            ClickType::Program(I::Int8 | I::Int16 | I::Int32 | I::Int64(_) | I::Int128)
        )
    ) {
        return Ok(());
    }
    let (kind, example) = if unsigned {
        ("unsigned", "uint32")
    } else {
        ("signed", "int32")
    };
    Err(format!(
        "type `{}` does not satisfy `{family}`; use a typed {kind} operand or write the type argument explicitly, for example `<{example}>`",
        validation::describe_click_type(ty)
    ))
}

pub(super) fn check_bounds(
    bounds: &TypeBounds,
    substitution: &TypeSubstitution,
    datatypes: &crate::kernel::DatatypeDeclarations,
    catalog: &bounds::Catalog,
    allowed: &TypeBounds,
) -> Result<(), String> {
    for (name, bound) in bounds {
        crate::instrumentation::record_deterministic_work(1);
        let ty = substitution
            .get(name)
            .ok_or_else(|| format!("unresolved type parameter `{name}`"))?;
        check_requirements(bound, ty, datatypes, catalog, allowed)?;
    }
    Ok(())
}

pub(super) fn forwarded_parameter(ty: &ClickType) -> Option<&str> {
    match ty {
        ClickType::Parameter(p)
        | ClickType::Algebraic(AlgebraicTypeApplication {
            rigid: true,
            name: p,
            ..
        }) => Some(p.as_str()),
        ClickType::Program(InterfaceType::Parameter(p)) if p.has_abstract_size() => Some(p.name()),
        _ => None,
    }
}

pub(super) fn check_requirements(
    required: &TypeBound,
    ty: &ClickType,
    datatypes: &crate::kernel::DatatypeDeclarations,
    catalog: &bounds::Catalog,
    allowed: &TypeBounds,
) -> Result<(), String> {
    Evidence {
        catalog,
        imports: None,
        allowed,
        source: None,
    }
    .check(required, ty, || Ok(datatypes))
}

/// A logical parameter, an enclosing resource parameter and a compiler
/// parameter have different scopes. All applications follow the same
/// instance and parent rules after selecting the caller's evidence.
pub(super) struct Evidence<'a> {
    pub catalog: &'a bounds::Catalog,
    pub imports: Option<&'a bounds::Catalog>,
    pub allowed: &'a TypeBounds,
    pub source: Option<&'a bounds::Catalog>,
}

impl Evidence<'_> {
    pub(super) fn check<'d>(
        &self,
        required: &TypeBound,
        ty: &ClickType,
        datatypes: impl Fn() -> Result<&'d crate::kernel::DatatypeDeclarations, String>,
    ) -> Result<(), String> {
        bounds::visit_requirements(required, ty, &mut |name, ty| {
            match name {
                "Packable" => check_packable(ty, datatypes()?, self.allowed)?,
                "uintn" | "intn" => check_native(ty, Some(self.allowed), name)?,
                _ => {
                    if let Some(p) = forwarded_parameter(ty) {
                        // A resource parameter may be represented by a program
                        // type. Its own declaration still takes precedence over
                        // compiler evidence for an unrelated parameter.
                        let supplied = if let Some(local) = self.allowed.get(p) {
                            local.contains(name)
                        } else if matches!(ty, ClickType::Program(InterfaceType::Parameter(_))) {
                            let scope = self.source.unwrap_or(self.catalog);
                            scope.program_bounds.contains(name)
                                || scope
                                    .program_parameters
                                    .get(p)
                                    .is_some_and(|set| set.contains(name))
                        } else {
                            false
                        };
                        if !supplied {
                            return Err(if self.source.is_some() && bounds::automatic(name) {
                                format!("requires `{p}: {name}`")
                            } else {
                                format!("type parameter `{p}` requires the bound `{p}: {name}`")
                            });
                        }
                    } else if matches!(name, "Copy" | "TrivialDrop") {
                        check_value_bound(
                            ty,
                            name,
                            self.source.is_some_and(|s| s.resources.native),
                        )?;
                    } else {
                        return self
                            .catalog
                            .visible_instance(name, ty, self.imports)
                            .map(Some);
                    }
                }
            }
            Ok(None)
        })
    }
}

/// Copy concerns the scalar value, never the permission to an object it
/// addresses. Pure mathematical models have no program cleanup, but that
/// says nothing about the nominal owner in a source language.
fn check_value_bound(ty: &ClickType, name: &str, native: bool) -> Result<(), String> {
    let satisfied = match ty {
        ClickType::Program(t) => {
            t.is_c_arithmetic()
                || matches!(t, InterfaceType::Int128 | InterfaceType::UInt128)
                || (!native && t.is_object_pointer())
        }
        ClickType::Integer => !native,
        ClickType::Algebraic(_) => !native && name == "TrivialDrop",
        _ => false,
    };
    if satisfied {
        Ok(())
    } else {
        Err(format!(
            "requires `{}: {name}`",
            validation::describe_click_type(ty)
        ))
    }
}

// Concrete callback and resource arguments can also enter at a proof
// application. A symbolic substitution here constructs the declaration
// itself. Forwarding calls check their lexical context in check_bounds.
fn check_bound_instances(
    bounds: &TypeBounds,
    substitution: &TypeSubstitution,
) -> Result<(), String> {
    for (name, bound) in bounds {
        let ty = substitution
            .get(name)
            .ok_or_else(|| format!("unresolved type parameter `{name}`"))?;
        if bound.contains("Packable") {
            check_packable_leaf(ty)?;
        }
        if forwarded_parameter(ty).is_none() {
            for name in ["Copy", "TrivialDrop"] {
                if bound.contains(name) {
                    check_value_bound(ty, name, false)?;
                }
            }
        }
        for family in ["uintn", "intn"] {
            if bound.contains(family) {
                check_native(ty, None, family)?;
            }
        }
    }
    Ok(())
}

pub(super) fn validate_type_parameter_list(
    kind: &str,
    name: &str,
    parameters: &[String],
) -> Result<(), ClickError> {
    let mut seen = BTreeSet::new();
    for parameter in parameters {
        if parser::is_c_type_keyword(parameter) || matches!(parameter.as_str(), "type" | "any") {
            return Err(ClickError::new(format!(
                "{kind} `{name}` type parameter `{parameter}` conflicts with a built-in type"
            )));
        }
        if !seen.insert(parameter) {
            return Err(ClickError::new(format!(
                "{kind} `{name}` repeats type parameter `{parameter}`"
            )));
        }
    }
    Ok(())
}

/// Seed the same substitution that inference checks against the operands.
/// A written list is complete, in declaration order, even for parameters
/// absent from every value argument.
pub(super) fn explicit_substitution(
    kind: &str,
    name: &str,
    parameters: &[String],
    types: &[ClickType],
) -> Result<TypeSubstitution, String> {
    let mut substitution = TypeSubstitution::new();
    if types.is_empty() {
        return Ok(substitution);
    }
    if types.len() != parameters.len() {
        return Err(format!(
            "{kind} `{name}` expects {} type argument{}, got {}",
            parameters.len(),
            if parameters.len() == 1 { "" } else { "s" },
            types.len()
        ));
    }
    for (parameter, ty) in parameters.iter().zip(types) {
        crate::instrumentation::record_deterministic_work(1);
        let actual = logical_application(ty).unwrap_or_else(|| ty.clone());
        bind_type_argument(parameter, actual, &mut substitution)?;
    }
    Ok(substitution)
}

pub(super) fn infer_type_substitution<'a>(
    kind: &str,
    name: &str,
    type_parameters: &[String],
    parameters: impl Iterator<Item = &'a ClickType>,
    arguments: &CallArguments,
    argument_types: impl IntoIterator<Item = Option<ClickType>>,
) -> Result<TypeSubstitution, String> {
    let allowed = type_parameters.iter().map(String::as_str).collect();
    let mut substitution = explicit_substitution(kind, name, type_parameters, &arguments.types)?;
    let mut literals = Vec::new();
    let error = |message| {
        if arguments.types.is_empty() {
            format!("cannot infer type arguments for {kind} `{name}`: {message}")
        } else {
            format!("invalid arguments for {kind} `{name}`: {message}")
        }
    };
    for (index, (parameter, actual)) in parameters.zip(argument_types).enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        if parameter == &ClickType::Integer {
            continue;
        }
        // Already lowered calls have concrete types and no syntax.
        if let Some(term) = arguments.get(index)
            && let Some(binder) = integer_inference::deferred_numeral(parameter, term)
        {
            literals.push((binder, term));
        } else if let Some(actual) = actual {
            unify_click_type(parameter, &actual, &allowed, &mut substitution).map_err(error)?;
        }
    }
    // Bare arguments are flexible until every independent occurrence
    // has contributed. The default has no machine range or width.
    for (binder, term) in literals {
        match substitution.get(binder) {
            Some(ClickType::Integer) => continue,
            Some(ClickType::Program(ty))
                if let Some(fits) = validation::literal_fits(term, *ty) =>
            {
                if !fits {
                    return Err(error(format!(
                        "`{}` is not a value of {}",
                        diagnostics::describe_contract_expression(term),
                        validation::describe_click_type(&ClickType::Program(*ty)),
                    )));
                }
            }
            Some(ty) => {
                return Err(error(format!(
                    "an integer literal cannot supply {}",
                    validation::describe_click_type(ty)
                )));
            }
            None => {
                bind_type_argument(binder, ClickType::Integer, &mut substitution).map_err(error)?
            }
        }
    }
    let missing = type_parameters
        .iter()
        .filter(|parameter| !substitution.contains_key(*parameter))
        .cloned()
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        return Err(format!(
            "cannot infer type argument{} {} for {kind} `{name}`",
            if missing.len() == 1 { "" } else { "s" },
            missing.join(", ")
        ));
    }
    Ok(substitution)
}

/// Peel constructors in lockstep. Only the outermost argument may
/// undergo array-to-pointer decay. An unsized slice target is matched
/// explicitly, so a string is never inferred as a slice of bytes.
fn infer_element(mut pattern: InterfaceType, mut actual: InterfaceType) -> Option<InterfaceType> {
    let mut outer = true;
    loop {
        match pattern {
            InterfaceType::Parameter(_) => return Some(actual),
            InterfaceType::Pointer(child) => {
                pattern = child.get();
                actual = if outer && let Some(element) = actual.array_element_type() {
                    element
                } else {
                    actual.pointee()?
                };
                if matches!(pattern, InterfaceType::Parameter(_))
                    && matches!(
                        actual,
                        InterfaceType::Void
                            | InterfaceType::Opaque
                            | InterfaceType::Slice(_)
                            | InterfaceType::Str
                            | InterfaceType::Function(_)
                    )
                {
                    return None;
                }
            }
            InterfaceType::Array(child, n) => {
                let (element, length) = actual.array_parts()?;
                if n != length {
                    return None;
                }
                pattern = child.get();
                actual = element;
            }
            InterfaceType::Slice(child) => {
                let InterfaceType::Slice(element) = actual else {
                    return None;
                };
                pattern = child.get();
                actual = element.get();
            }
            _ => return None,
        }
        outer = false;
    }
}

pub(super) fn unify_click_type(
    pattern: &ClickType,
    actual: &ClickType,
    allowed: &BTreeSet<&str>,
    substitution: &mut TypeSubstitution,
) -> Result<(), String> {
    // In a logical datatype position the program value supplies its
    // whole application. For example, reveal on a Rust enum slot needs
    // Option<ptr<T>>, including the argument of the imported Option.
    // A program position still checks the actual program type.
    let value_type = match (pattern, actual) {
        (ClickType::Algebraic(_) | ClickType::Parameter(_), _) => logical_application(actual),
        _ => primitive_instance_value_type(actual),
    };
    let actual = value_type.as_ref().unwrap_or(actual);
    match pattern {
        ClickType::Proposition => {
            if actual == &ClickType::Proposition {
                Ok(())
            } else {
                Err("expected Prop argument".into())
            }
        }
        ClickType::Resource if actual == &ClickType::Resource => Ok(()),
        ClickType::Resource => Err("expected Resource argument".into()),
        ClickType::Function { parameters, result } => {
            let ClickType::Function {
                parameters: actual_parameters,
                result: actual_result,
            } = actual
            else {
                return Err("expected a specification function type".into());
            };
            if parameters.len() != actual_parameters.len() {
                return Err("specification function arity mismatch".into());
            }
            for (pattern, actual) in parameters.iter().zip(actual_parameters) {
                unify_click_type(pattern, actual, allowed, substitution)?;
            }
            unify_click_type(result, actual_result, allowed, substitution)
        }
        ClickType::Parameter(name) if allowed.contains(name.as_str()) => {
            bind_type_argument(name, actual.clone(), substitution)
        }
        ClickType::Parameter(name) => Err(format!("unknown type parameter `{name}`")),
        ClickType::Program(expected)
            if expected
                .element_parameter()
                .is_some_and(|name| allowed.contains(name.name())) =>
        {
            let name = expected.element_parameter().expect("matched parameter");
            let element = actual
                .interface_type()
                .and_then(|ty| infer_element(*expected, ty))
                .ok_or_else(|| {
                    let expected =
                        if matches!(expected.pointee(), Some(InterfaceType::Parameter(_))) {
                            "a typed pointer argument".into()
                        } else {
                            validation::describe_click_type(pattern)
                        };
                    format!(
                        "expected {expected}, got {}",
                        validation::describe_click_type(actual)
                    )
                })?;
            // A rigid pointee in a checked theorem is a program type.
            // Keep its carrier just as an explicit argument from the
            // enclosing theorem does. Reopening it as a lexical parameter
            // would make `ptr<T>(p)` disagree with `ptr(p)` for p: T*.
            bind_type_argument(name.name(), ClickType::Program(element), substitution)
        }
        ClickType::Program(expected) => match actual {
            ClickType::Program(actual)
                if validation::click_types_compatible(*actual, *expected) =>
            {
                Ok(())
            }
            _ => Err(format!(
                "expected {}, got {}",
                validation::describe_click_type(pattern),
                validation::describe_click_type(actual)
            )),
        },
        ClickType::Integer => match actual {
            ClickType::Integer => Ok(()),
            _ => Err(format!(
                "expected {}, got {}",
                validation::describe_click_type(pattern),
                validation::describe_click_type(actual)
            )),
        },
        ClickType::Algebraic(expected) => {
            let ClickType::Algebraic(actual) = actual else {
                return Err(format!(
                    "expected {}, got {}",
                    validation::describe_click_type(pattern),
                    validation::describe_click_type(actual)
                ));
            };
            // A constructor that leaves out its type arguments, where
            // nothing around it fixed them, reaches here as the bare name.
            if !actual.rigid
                && expected.name == actual.name
                && actual.arguments.is_empty()
                && !expected.arguments.is_empty()
            {
                return Err(format!(
                    "a `{}` constructor leaves out its type arguments and nothing around it fixes them; write them, as in `{}<...>::...`",
                    actual.name, actual.name
                ));
            }
            if expected.rigid != actual.rigid
                || expected.name != actual.name
                || expected.arguments.len() != actual.arguments.len()
            {
                return Err(format!(
                    "expected {}, got {}",
                    validation::describe_click_type(pattern),
                    validation::describe_click_type(&ClickType::Algebraic(actual.clone()))
                ));
            }
            for (expected, actual) in expected.arguments.iter().zip(&actual.arguments) {
                unify_click_type(expected, actual, allowed, substitution)?;
            }
            Ok(())
        }
    }
}

pub(super) fn instantiate_click_type(
    click_type: &ClickType,
    substitution: &TypeSubstitution,
) -> Result<ClickType, String> {
    match click_type {
        ClickType::Proposition => Ok(ClickType::Proposition),
        ClickType::Resource => Ok(ClickType::Resource),
        ClickType::Function { parameters, result } => Ok(ClickType::Function {
            parameters: parameters
                .iter()
                .map(|ty| instantiate_click_type(ty, substitution))
                .collect::<Result<_, _>>()?,
            result: Box::new(instantiate_click_type(result, substitution)?),
        }),
        ClickType::Parameter(name) => substitution
            .get(name)
            .ok_or_else(|| format!("unresolved type parameter `{name}`"))
            .and_then(|argument| {
                if matches!(
                    argument,
                    ClickType::Program(InterfaceType::Struct(_) | InterfaceType::Union(_))
                ) {
                    return Err(format!(
                        "struct type `{}` requires a pointer; struct values are not supported",
                        validation::describe_click_type(argument)
                    ));
                }
                Ok(argument.clone())
            }),
        ClickType::Program(ty) => {
            let Some(element) = ty
                .element_parameter()
                .and_then(|name| substitution.get(name.name()))
            else {
                return Ok(click_type.clone());
            };
            let element = program_element_type(element).ok_or_else(|| {
                format!(
                    "pointer element type `{}` must have a C representation",
                    validation::describe_click_type(element)
                )
            })?;
            Ok(ClickType::Program(ty.map_leaf(|_| element)))
        }
        ClickType::Integer => Ok(ClickType::Integer),
        ClickType::Algebraic(application) => Ok(ClickType::Algebraic(instantiate_algebraic_type(
            application,
            substitution,
        )?)),
    }
}

pub(in crate::surface) fn program_element_type(element: &ClickType) -> Option<InterfaceType> {
    Some(match element {
        ClickType::Parameter(parameter) => {
            InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(parameter))
        }
        ClickType::Program(element) => *element,
        _ => return None,
    })
}

pub(in crate::surface) fn slice_of_element(element: &ClickType) -> Option<InterfaceType> {
    program_element_type(element)?.ptr().widened()
}

pub(super) fn instantiate_algebraic_type(
    application: &AlgebraicTypeApplication,
    substitution: &TypeSubstitution,
) -> Result<AlgebraicTypeApplication, String> {
    Ok(AlgebraicTypeApplication {
        rigid: application.rigid,
        name: application.name.clone(),
        arguments: application
            .arguments
            .iter()
            .map(|argument| instantiate_click_type(argument, substitution))
            .collect::<Result<Vec<_>, _>>()?,
    })
}

/// A primitive held in a program carrier raises to its declared application.
pub(super) fn primitive_instance_value_type(click_type: &ClickType) -> Option<ClickType> {
    let ClickType::Program(InterfaceType::Parameter(name)) = click_type else {
        return None;
    };
    let instance = name.primitive_instance()?;
    Some(click_type_from_algebraic_value_type(
        &AlgebraicValueType::Application(instance.clone()),
    ))
}

pub(super) fn click_type_from_algebraic_value_type(value_type: &AlgebraicValueType) -> ClickType {
    match value_type {
        AlgebraicValueType::Parameter(name) => ClickType::Algebraic(AlgebraicTypeApplication {
            rigid: true,
            name: name.clone(),
            arguments: Vec::new(),
        }),
        AlgebraicValueType::Program(interface_type) => {
            ClickType::Program(InterfaceType::from(*interface_type))
        }
        AlgebraicValueType::ObjectPointer(interface_type, _) => {
            ClickType::Program(InterfaceType::from(*interface_type))
        }
        AlgebraicValueType::Integer => ClickType::Integer,
        AlgebraicValueType::Application(app) => ClickType::Algebraic(AlgebraicTypeApplication {
            rigid: false,
            name: app.name().to_owned(),
            arguments: app
                .arguments()
                .iter()
                .map(click_type_from_algebraic_value_type)
                .collect(),
        }),
    }
}

pub(super) fn type_identity(ty: &ClickType) -> String {
    match ty {
        // Keep an abstract program element distinct from a datatype of
        // the same name at every pointer depth, including on replay.
        ClickType::Program(program) => {
            let mut leaf = *program;
            let mut depth = 0;
            while let InterfaceType::Pointer(child) = leaf {
                depth += 1;
                leaf = child.get();
            }
            if let InterfaceType::Parameter(element) = leaf
                && element.is_type_parameter()
            {
                format!("[element {}]{}", element.name(), "*".repeat(depth))
            } else {
                validation::describe_click_type(ty)
            }
        }
        ClickType::Algebraic(application) if application.rigid => {
            format!("[rigid {}]", application.name)
        }
        ClickType::Algebraic(application) if !application.arguments.is_empty() => format!(
            "{}<{}>",
            application.name,
            application
                .arguments
                .iter()
                .map(type_identity)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => validation::describe_click_type(ty),
    }
}

/// Synthesis and diagnostics read retained names back into syntax. A name without
/// a Surface spelling cannot select a different instance on replay.
pub(super) fn raise_call(name: &str, values: Vec<SyntaxTerm>) -> Option<(String, CallArguments)> {
    let Some((source, suffix)) = name.split_once("::<") else {
        return Some((name.to_owned(), values.into()));
    };
    let suffix = suffix.strip_suffix('>')?;
    let types = parser::instance_arguments(suffix)?;
    let canonical = types
        .iter()
        .map(type_identity)
        .collect::<Vec<_>>()
        .join(", ");
    if canonical != suffix {
        return None;
    }
    Some((source.to_owned(), CallArguments::typed(types, values)))
}

pub(super) fn instance_name(
    name: &str,
    type_parameters: &[String],
    substitution: &TypeSubstitution,
) -> Result<String, String> {
    if type_parameters.is_empty() {
        return Ok(name.to_string());
    }
    let arguments = type_parameters
        .iter()
        .map(|parameter| {
            substitution
                .get(parameter)
                .map(type_identity)
                .ok_or_else(|| format!("unresolved type parameter `{parameter}`"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!("{name}::<{}>", arguments.join(", ")))
}

pub(super) fn instantiate_function(
    definition: &ClickFunctionDefinition,
    substitution: &TypeSubstitution,
) -> Result<ClickFunctionDefinition, String> {
    check_bound_instances(&definition.type_bounds, substitution)?;
    let return_type = instantiate_click_type(definition.return_type(), substitution)?;
    let return_object_class = return_type
        .pointer_object_class()
        .or_else(|| definition.return_object_class().cloned());
    Ok(ClickFunctionDefinition {
        name: instance_name(
            definition.name(),
            definition.type_parameters(),
            substitution,
        )?,
        type_parameters: Vec::new(),
        type_bounds: Default::default(),
        parameters: definition
            .parameters()
            .iter()
            .map(|parameter| instantiate_parameter(parameter, substitution))
            .collect::<Result<Vec<_>, _>>()?,
        return_type,
        return_object_class,
        decreases: definition
            .decreases()
            .map(|expression| instantiate_expression(expression, substitution))
            .transpose()?,
        body: definition
            .body()
            .map(|body| instantiate_expression(body, substitution))
            .transpose()?,
    })
}

fn infer_surface_call(
    kind: &str,
    name: &str,
    type_parameters: &[String],
    parameters: &[FunctionParameter],
    arguments: &CallArguments,
    argument_type: &dyn Fn(&SyntaxTerm) -> Option<ClickType>,
) -> Result<TypeSubstitution, String> {
    let argument_types = parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| match parameter.click_type() {
            ClickType::Program(ty) if ty.element_parameter().is_none() => {
                Some(parameter.click_type().clone())
            }
            expected if integer_inference::deferred_numeral(expected, argument).is_some() => None,
            _ => argument_type(argument),
        });
    infer_type_substitution(
        kind,
        name,
        type_parameters,
        parameters.iter().map(|parameter| parameter.click_type()),
        arguments,
        argument_types,
    )
}

pub(super) fn instantiate_function_for_surface_call(
    definition: &ClickFunctionDefinition,
    arguments: &CallArguments,
    argument_type: &dyn Fn(&SyntaxTerm) -> Option<ClickType>,
    definitions: SpecDefinitions<'_>,
) -> Result<ClickFunctionDefinition, String> {
    if definition.type_parameters().is_empty() {
        return Ok(definition.clone());
    }
    let substitution = infer_surface_call(
        "function",
        definition.name(),
        definition.type_parameters(),
        definition.parameters(),
        arguments,
        argument_type,
    )?;
    definitions.check_type_arguments(&definition.type_bounds, &substitution)?;
    bounds::select_function(definitions.functions, definition, &substitution)
}

/// An explicit cast fixes the argument's logical C type. Its destination
/// spelling is not evidence that the original object has that class; the
/// existing kernel argument/constructor check still consumes the value.
pub(super) fn explicit_cast_click_type(expression: &SyntaxTerm) -> Option<ClickType> {
    let target_type = match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::Cast { target_type, .. })
        | SyntaxTerm::CUnary {
            op: CUnaryOp::Cast(CastShape { target_type, .. }),
            ..
        } => target_type,
        _ => return None,
    };
    Some(ClickType::Program(InterfaceType::from(*target_type)))
}

pub(super) fn click_type_from_retained_value(value: &crate::kernel::ExecutionValue) -> ClickType {
    ClickType::Program(InterfaceType::from(value.program_type()))
}

pub(super) fn click_type_from_stored_value(
    value: &crate::kernel::RetainedProgramValue,
) -> ClickType {
    ClickType::Program(InterfaceType::from(value.program_type()))
}

pub(super) fn syntactic_expression_type(
    expression: &SyntaxTerm,
    variable: &dyn Fn(&str) -> Option<ClickType>,
    program: Option<&ProgramValueBindings>,
    definitions: Option<SpecDefinitions<'_>>,
) -> Option<ClickType> {
    // A proof or reveal sees the rigid instantiation. Give a calculated
    // argument the same identity as a variable of the parameter type.
    if let SyntaxTerm::MachineContext(ty, _) = expression {
        return Some(machine_context::rigid_type(*ty));
    }
    integer_inference::infer::<std::convert::Infallible>(
        expression,
        integer_inference::Context::Value,
        &|leaf| Ok(syntactic_leaf_type(leaf, variable, program, definitions)),
    )
    .unwrap()
}

fn syntactic_leaf_type(
    expression: &SyntaxTerm,
    variable: &dyn Fn(&str) -> Option<ClickType>,
    program: Option<&ProgramValueBindings>,
    definitions: Option<SpecDefinitions<'_>>,
) -> Option<ClickType> {
    if let Some(cast_type) = explicit_cast_click_type(expression) {
        return Some(cast_type);
    }
    // A qualified name always reads the source binding. A lexical
    // lookup may instead select a proof binder or the return value.
    let program_type = |name: &str| {
        program?
            .get_retained(name)
            .map(click_type_from_stored_value)
    };
    match expression {
        SyntaxTerm::ProgramBinding(name) => program_type(name),
        SyntaxTerm::Call { name, arguments } => {
            let function = definitions?.functions.get(name)?;
            if function.type_parameters().is_empty() {
                return Some(function.return_type().clone());
            }
            let substitution = infer_surface_call(
                "function",
                name,
                function.type_parameters(),
                function.parameters(),
                arguments,
                &|argument| syntactic_expression_type(argument, variable, program, definitions),
            )
            .ok()?;
            instantiate_click_type(function.return_type(), &substitution).ok()
        }
        SyntaxTerm::Package { form, .. } => Some(ClickType::Algebraic(form.result())),
        SyntaxTerm::TypeValue(_) | SyntaxTerm::TypeOf(_) => Some(ClickType::type_value()),

        SyntaxTerm::Lambda {
            parameters, result, ..
        } => Some(lambdas::signature(parameters, result)),
        SyntaxTerm::Apply { function, .. } => {
            match syntactic_expression_type(function, variable, program, definitions)? {
                ClickType::Function { result, .. } => Some(*result),
                _ => None,
            }
        }

        SyntaxTerm::Resource(_) => Some(ClickType::Resource),
        // A resolved field already carries its instantiated type, even
        // when it is the only argument that determines T in a reveal.
        SyntaxTerm::ResourceField(access) => access.click_type.clone(),
        SyntaxTerm::AlgebraicVariable { algebraic_type, .. }
        | SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
            Some(ClickType::Algebraic(algebraic_type.clone()))
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
            Some(click_type_from_stored_value(value.retained()))
        }
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) => variable(name),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => syntactic_expression_type(inner, variable, program, definitions),
        // Use the static query's lexical index for nested bindings and
        // instantiated match fields. Looking at a body in the outer scope
        // alone can select a different generic instance for a reveal.
        SyntaxTerm::Let { .. } | SyntaxTerm::AlgebraicMatch { .. } if definitions.is_some() => {
            validation::validate_query(
                expression,
                definitions?,
                |name| variable(name.written()?),
                program_type,
            )
            .ok()
            .flatten()
        }
        SyntaxTerm::Let { body, .. } => {
            syntactic_expression_type(body, variable, program, definitions)
        }
        _ => None,
    }
}

/// Resolve only the binding named in the argument. A reveal can be in
/// a proof with many unrelated bindings.
pub(super) fn concrete_variable_type(
    name: &str,
    values: &ProgramValueBindings,
    algebraic_values: &PersistentBinderMap<SpecAlgebraicExpression>,
    integers: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    result: Option<FixedStateResult<'_>>,
) -> Option<ClickType> {
    // In a return claim the C parameter spelling `result` remains in
    // `values` for `program::result`. A bare reference selects the return.
    if name == "result"
        && let Some(result) = result
    {
        let ty = match result {
            FixedStateResult::Native(value) => value.program_type(),
            FixedStateResult::Retained(value) => value.program_type(),
        };
        return Some(ClickType::Program(InterfaceType::from(ty)));
    }
    if integers.get(name).is_some() {
        return Some(ClickType::Integer);
    }
    if let Some(value) = algebraic_values.get(name) {
        return Some(click_type_from_algebraic_value_type(
            &value.algebraic_type.value_type(),
        ));
    }
    values.get_retained(name).map(click_type_from_stored_value)
}

pub(super) fn instantiate_predicate(
    definition: &PredicateDefinition,
    substitution: &TypeSubstitution,
) -> Result<PredicateDefinition, String> {
    check_bound_instances(&definition.type_bounds, substitution)?;
    Ok(PredicateDefinition {
        name: instance_name(
            definition.name(),
            definition.type_parameters(),
            substitution,
        )?,
        type_parameters: Vec::new(),
        type_bounds: Default::default(),
        parameters: definition
            .parameters()
            .iter()
            .map(|parameter| instantiate_parameter(parameter, substitution))
            .collect::<Result<Vec<_>, _>>()?,
        body: definition
            .body()
            .map(|body| instantiate_proposition(body, substitution))
            .transpose()?,
    })
}

pub(super) fn instantiate_predicate_for_surface_call(
    definition: &PredicateDefinition,
    arguments: &CallArguments,
) -> Result<PredicateDefinition, String> {
    if definition.type_parameters().is_empty() {
        return Ok(definition.clone());
    }
    let substitution = infer_surface_call(
        "predicate",
        definition.name(),
        definition.type_parameters(),
        definition.parameters(),
        arguments,
        &|argument| syntactic_expression_type(argument, &|_| None, None, None),
    )?;
    instantiate_predicate(definition, &substitution)
}

/// Substitutes `substitution` into a theorem, its proof included. Proving
/// a generic theorem uses this once, with each type parameter replaced by a
/// rigid type that stands for an arbitrary one, so a generic theorem is
/// proved once, not per use (`verify_theorem_definition`). Applying a
/// theorem at concrete types uses [`instantiate_theorem_statement`], which
/// leaves the proof out.
pub(super) fn instantiate_theorem(
    definition: &TheoremDefinition,
    substitution: &TypeSubstitution,
) -> Result<TheoremDefinition, String> {
    instantiate_theorem_with_proof(definition, substitution, true)
}

/// Instantiate a checked declaration for application without visiting its
/// proof: a use of the theorem at concrete types. Proving it is
/// [`instantiate_theorem`] at rigid types.
pub(super) fn instantiate_theorem_statement(
    definition: &TheoremDefinition,
    substitution: &TypeSubstitution,
) -> Result<TheoremDefinition, String> {
    if definition.type_parameters().is_empty() {
        return Ok(TheoremDefinition {
            kind: definition.kind,
            generic_pointer_parameters: definition.generic_pointer_parameters.clone(),
            body: parser::DeclarationBody::default(),
            name: definition.name.clone(),
            type_parameters: Vec::new(),
            type_bounds: Default::default(),
            parameters: definition.parameters.clone(),
            executes: definition.executes.clone(),
            requires: definition.requires.clone(),
            ensures: definition
                .ensures
                .iter()
                .map(|ensure| EnsureClause {
                    refinement: ensure.refinement.clone(),
                    proof_bindings: ensure.proof_bindings.clone(),
                    proof_goal: ensure.proof_goal.clone(),
                    name: ensure.name.clone(),
                    ensure: ensure.ensure.clone(),
                    proof: SourceProof::Default,
                    borrowed: ensure.borrowed,
                    view_source: ensure.view_source,
                    condition: ensure.condition.clone(),
                })
                .collect(),
            ensure_source_clauses: definition.ensure_source_clauses.clone(),
        });
    }
    instantiate_theorem_with_proof(definition, substitution, false)
}

/// Writes the byte size of each `T*` parameter's element for the `sizeof(T)`
/// the statement names. `width` gives the size at this instance, and its
/// refusal is reported only when the statement reads that size.
pub(super) fn fix_element_sizes(
    generic: &TheoremDefinition,
    instance: &mut TheoremDefinition,
    width: impl Fn(&str) -> Result<u32, String>,
) -> Result<(), String> {
    for name in generic
        .parameters()
        .iter()
        .filter_map(FunctionParameter::element_type_parameter)
        .collect::<BTreeSet<_>>()
    {
        let size = crate::kernel::TypeParameterName::intern(&name).size_expression();
        let bytes = width(&name);
        let literal = u64::from(*bytes.as_ref().unwrap_or(&0));
        let equality = SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(size),
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint64_literal(literal),
            ),
        };
        for proposition in statement_propositions(instance) {
            if let Some(fixed) =
                rewrite_click_proposition_by_surface_equality(proposition, &equality)
            {
                bytes.clone()?;
                *proposition = fixed;
            }
        }
    }
    Ok(())
}

/// Whether the statement reads the size of one of its elements.
pub(super) fn reads_element_size(theorem: &TheoremDefinition) -> bool {
    fix_element_sizes(theorem, &mut theorem.clone(), |_| Err(String::new())).is_err()
}

fn statement_propositions(
    theorem: &mut TheoremDefinition,
) -> impl Iterator<Item = &mut SyntaxProposition> {
    let requires = theorem
        .requires
        .iter_mut()
        .filter_map(|requirement| match requirement {
            Requirement::Proposition(proposition) => Some(proposition),
            _ => None,
        });
    let ensures = theorem
        .ensures
        .iter_mut()
        .filter_map(|ensure| match &mut ensure.ensure {
            Ensure::Proposition(proposition) => Some(proposition),
            _ => None,
        });
    requires.chain(ensures)
}

fn instantiate_theorem_with_proof(
    definition: &TheoremDefinition,
    substitution: &TypeSubstitution,
    include_proof: bool,
) -> Result<TheoremDefinition, String> {
    check_bound_instances(&definition.type_bounds, substitution)?;
    let parameters = definition
        .parameters()
        .iter()
        .map(|parameter| instantiate_parameter(parameter, substitution))
        .collect::<Result<Vec<_>, _>>()?;
    let algebraic_parameters = parameters
        .iter()
        .enumerate()
        .filter_map(|(binder_index, parameter)| {
            let ClickType::Algebraic(algebraic_type) = parameter.click_type() else {
                return None;
            };
            Some((
                parameter.name().to_string(),
                SyntaxTerm::AlgebraicVariable {
                    name: parameter.name().into(),
                    algebraic_type: algebraic_type.clone(),
                    binder_index,
                },
            ))
        })
        .collect::<BTreeMap<_, _>>();
    instantiate_theorem_body(
        definition,
        substitution,
        include_proof,
        parameters,
        algebraic_parameters,
        instance_name(
            definition.name(),
            definition.type_parameters(),
            substitution,
        )?,
    )
}

pub(super) fn bind_theorem_callbacks(
    definition: &TheoremDefinition,
    bindings: BTreeMap<String, SyntaxTerm>,
) -> Result<TheoremDefinition, String> {
    instantiate_theorem_body(
        definition,
        &TypeSubstitution::default(),
        true,
        definition.parameters().to_vec(),
        bindings,
        definition.name().to_owned(),
    )
}

fn instantiate_theorem_body(
    definition: &TheoremDefinition,
    substitution: &TypeSubstitution,
    include_proof: bool,
    parameters: Vec<FunctionParameter>,
    algebraic_parameters: BTreeMap<String, SyntaxTerm>,
    name: String,
) -> Result<TheoremDefinition, String> {
    Ok(TheoremDefinition {
        kind: definition.kind,
        generic_pointer_parameters: definition.generic_pointer_parameters.clone(),
        body: if include_proof {
            definition.parsed_body().clone()
        } else {
            parser::DeclarationBody::default()
        },
        executes: definition.executes.clone(),
        name,
        type_parameters: Vec::new(),
        type_bounds: Default::default(),
        parameters,
        requires: definition
            .requires()
            .iter()
            .map(|requirement| {
                instantiate_requirement(requirement, substitution, &algebraic_parameters)
            })
            .collect::<Result<Vec<_>, _>>()?,
        ensures: definition
            .ensures()
            .iter()
            .map(|ensure| {
                instantiate_ensure_clause(
                    ensure,
                    substitution,
                    &algebraic_parameters,
                    include_proof,
                )
            })
            .collect::<Result<Vec<_>, _>>()?,
        ensure_source_clauses: definition.ensure_source_clauses.clone(),
    })
}

fn instantiate_requirement(
    requirement: &Requirement,
    substitution: &TypeSubstitution,
    algebraic_parameters: &BTreeMap<String, SyntaxTerm>,
) -> Result<Requirement, String> {
    Ok(match requirement {
        Requirement::Proposition(proposition) => {
            Requirement::Proposition(substitute_click_proposition(
                &instantiate_proposition(proposition, substitution)?,
                algebraic_parameters,
            )?)
        }
        requirement => requirement.clone(),
    })
}

fn instantiate_ensure_clause(
    ensure: &EnsureClause,
    substitution: &TypeSubstitution,
    algebraic_parameters: &BTreeMap<String, SyntaxTerm>,
    include_proof: bool,
) -> Result<EnsureClause, String> {
    let ensure_value = match ensure.ensure() {
        Ensure::Proposition(proposition) => Ensure::Proposition(substitute_click_proposition(
            &instantiate_proposition(proposition, substitution)?,
            algebraic_parameters,
        )?),
        resource @ Ensure::Resource(_) => resource.clone(),
    };
    Ok(EnsureClause {
        refinement: ensure.refinement.clone(),
        proof_bindings: ensure
            .proof_bindings
            .iter()
            .map(|(name, click_type, value)| {
                Ok((
                    name.clone(),
                    click_type
                        .as_ref()
                        .map(|click_type| instantiate_click_type(click_type, substitution))
                        .transpose()?,
                    substitute_contract_expression(
                        &instantiate_expression(value, substitution)?,
                        algebraic_parameters,
                    )?,
                ))
            })
            .collect::<Result<_, String>>()?,
        proof_goal: ensure
            .proof_goal
            .as_ref()
            .map(|goal| {
                substitute_click_proposition(
                    &instantiate_proposition(goal, substitution)?,
                    algebraic_parameters,
                )
            })
            .transpose()?,
        name: ensure.name.clone(),
        ensure: ensure_value,
        proof: if include_proof {
            instantiate_source_proof(ensure.proof(), substitution, algebraic_parameters)?
        } else {
            SourceProof::Default
        },
        borrowed: ensure.borrowed,
        view_source: ensure.view_source,
        condition: ensure
            .condition()
            .map(|condition| {
                substitute_click_proposition(
                    &instantiate_proposition(condition, substitution)?,
                    algebraic_parameters,
                )
            })
            .transpose()?,
    })
}

fn instantiate_source_proof(
    proof: &SourceProof,
    substitution: &TypeSubstitution,
    algebraic_parameters: &BTreeMap<String, SyntaxTerm>,
) -> Result<SourceProof, String> {
    Ok(match proof {
        SourceProof::Default => SourceProof::Default,
        SourceProof::Tactic(tactic) => SourceProof::Tactic(*tactic),
        SourceProof::Script(tactics) => SourceProof::Script(
            tactics
                .iter()
                .map(|tactic| instantiate_proof_tactic(tactic, substitution, algebraic_parameters))
                .collect::<Result<Vec<_>, _>>()?,
        ),
    })
}

fn instantiate_arguments(
    arguments: &CallArguments,
    substitution: &TypeSubstitution,
    expression: impl FnMut(&SyntaxTerm) -> Result<SyntaxTerm, String>,
) -> Result<CallArguments, String> {
    let mut instantiated =
        arguments.with_values(arguments.iter().map(expression).collect::<Result<_, _>>()?);
    instantiated.types = arguments
        .types
        .iter()
        .map(|ty| instantiate_click_type(ty, substitution))
        .collect::<Result<_, _>>()?;
    Ok(instantiated)
}

fn instantiate_theorem_application(
    application: &TheoremApplication,
    substitution: &TypeSubstitution,
    algebraic_parameters: &BTreeMap<String, SyntaxTerm>,
) -> Result<TheoremApplication, String> {
    Ok(TheoremApplication {
        name: application.name.clone(),
        arguments: instantiate_arguments(&application.arguments, substitution, |argument| {
            substitute_contract_expression(
                &instantiate_expression(argument, substitution)?,
                algebraic_parameters,
            )
        })?,
    })
}

fn instantiate_proof_tactics(
    tactics: &[ProofTactic],
    substitution: &TypeSubstitution,
    algebraic_parameters: &BTreeMap<String, SyntaxTerm>,
) -> Result<Vec<ProofTactic>, String> {
    tactics
        .iter()
        .map(|tactic| instantiate_proof_tactic(tactic, substitution, algebraic_parameters))
        .collect()
}

fn instantiate_proof_tactic(
    tactic: &ProofTactic,
    substitution: &TypeSubstitution,
    algebraic_parameters: &BTreeMap<String, SyntaxTerm>,
) -> Result<ProofTactic, String> {
    crate::instrumentation::record_deterministic_work(1);
    let expression = |value: &SyntaxTerm| {
        substitute_contract_expression(
            &instantiate_expression(value, substitution)?,
            algebraic_parameters,
        )
    };
    let proposition = |value: &SyntaxProposition| {
        substitute_click_proposition(
            &instantiate_proposition(value, substitution)?,
            algebraic_parameters,
        )
    };
    Ok(match tactic {
        ProofTactic::Match(proof_match) => ProofTactic::Match(std::sync::Arc::new(ProofMatch {
            scrutinee: expression(&proof_match.scrutinee)?,
            ensuring: proof_match.ensuring.clone(),
            arms: proof_match
                .arms
                .iter()
                .map(|arm| {
                    let mut scoped_parameters = algebraic_parameters.clone();
                    for binding in &arm.bindings {
                        scoped_parameters.remove(binding);
                    }
                    Ok(ProofInductionArm {
                        type_name: arm.type_name.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        tactics: instantiate_proof_tactics(
                            &arm.tactics,
                            substitution,
                            &scoped_parameters,
                        )?,
                    })
                })
                .collect::<Result<_, String>>()?,
        })),
        ProofTactic::Reveal(target) => ProofTactic::Reveal(proposition(target)?),
        ProofTactic::ApplyInduction {
            hypothesis,
            arguments,
        } => ProofTactic::ApplyInduction {
            hypothesis: hypothesis.clone(),
            arguments: arguments
                .iter()
                .map(&expression)
                .collect::<Result<Vec<_>, _>>()?,
        },
        ProofTactic::ApplyTheorem(application) => ProofTactic::ApplyTheorem(
            instantiate_theorem_application(application, substitution, algebraic_parameters)?,
        ),
        ProofTactic::IntroBlock { binder, body } => ProofTactic::IntroBlock {
            binder: binder.clone(),
            body: instantiate_proof_tactics(body, substitution, algebraic_parameters)?,
        },
        ProofTactic::Readings(readings) => readings
            .map(|reading| {
                instantiate_proof_tactic(reading, substitution, algebraic_parameters)
                    .map_err(ClickError::new)
            })
            .map_err(|error| error.to_string())?,
        ProofTactic::Have(have) => ProofTactic::Have(ProofHave {
            name: have.name.clone(),
            proposition: proposition(&have.proposition)?,
            proof: instantiate_source_proof(&have.proof, substitution, algebraic_parameters)?,
        }),
        ProofTactic::If(proof_if) => ProofTactic::If(ProofIf {
            condition: proposition(&proof_if.condition)?,
            ensuring: proof_if.ensuring.clone(),
            then_tactics: instantiate_proof_tactics(
                &proof_if.then_tactics,
                substitution,
                algebraic_parameters,
            )?,
            else_tactics: instantiate_proof_tactics(
                &proof_if.else_tactics,
                substitution,
                algebraic_parameters,
            )?,
        }),
        ProofTactic::CloseInvariantsBy(body) => ProofTactic::CloseInvariantsBy(
            instantiate_proof_tactics(body, substitution, algebraic_parameters)?,
        ),
        ProofTactic::StepProved { step, proof } => ProofTactic::StepProved {
            step: Box::new(instantiate_proof_tactic(
                step,
                substitution,
                algebraic_parameters,
            )?),
            proof: match proof {
                StepProof::By(body) => StepProof::By(StepBody {
                    tactics: instantiate_proof_tactics(body, substitution, algebraic_parameters)?,
                    scope: body.scope.clone(),
                }),
                StepProof::Requires(entries) => StepProof::Requires(
                    entries
                        .iter()
                        .map(|entry| {
                            Ok(StepRequirement {
                                label: entry.label.clone(),
                                have: ProofHave {
                                    name: None,
                                    proposition: proposition(&entry.have.proposition)?,
                                    proof: instantiate_source_proof(
                                        &entry.have.proof,
                                        substitution,
                                        algebraic_parameters,
                                    )?,
                                },
                            })
                        })
                        .collect::<Result<_, String>>()?,
                ),
            },
        },
        ProofTactic::All(all) => ProofTactic::All(ProofAll {
            arms: all
                .arms
                .iter()
                .map(|arm| {
                    Ok(ProofAllArm {
                        proposition: proposition(&arm.proposition)?,
                        tactics: instantiate_proof_tactics(
                            &arm.tactics,
                            substitution,
                            algebraic_parameters,
                        )?,
                    })
                })
                .collect::<Result<_, String>>()?,
        }),
        ProofTactic::Both(both) => ProofTactic::Both(ProofBoth {
            left_tactics: instantiate_proof_tactics(
                &both.left_tactics,
                substitution,
                algebraic_parameters,
            )?,
            right_tactics: instantiate_proof_tactics(
                &both.right_tactics,
                substitution,
                algebraic_parameters,
            )?,
        }),
        ProofTactic::Cases(cases) => ProofTactic::Cases(cases.try_map(
            |assumption| proposition(assumption),
            |tactics| instantiate_proof_tactics(tactics, substitution, algebraic_parameters),
        )?),
        ProofTactic::ApplyFact(fact) => ProofTactic::ApplyFact(proposition(fact)?),
        ProofTactic::ApplyFactUsing { fact, premises } => ProofTactic::ApplyFactUsing {
            fact: proposition(fact)?,
            premises: premises
                .iter()
                .map(proposition)
                .collect::<Result<Vec<_>, _>>()?,
        },
        ProofTactic::CheckUintn(premises) => ProofTactic::CheckUintn(
            premises
                .iter()
                .map(proposition)
                .collect::<Result<Vec<_>, _>>()?,
        ),
        ProofTactic::ArithmeticUsing(premises) => ProofTactic::ArithmeticUsing(
            premises
                .iter()
                .map(proposition)
                .collect::<Result<Vec<_>, _>>()?,
        ),
        ProofTactic::Rewrite(value) => ProofTactic::Rewrite(proposition(value)?),
        ProofTactic::Instantiate {
            quantified,
            arguments,
        } => ProofTactic::Instantiate {
            quantified: proposition(quantified)?,
            arguments: arguments.iter().map(expression).collect::<Result<_, _>>()?,
        },
        ProofTactic::Deduce(deduce) => ProofTactic::Deduce(ProofDeduce {
            premises: deduce
                .premises
                .iter()
                .map(proposition)
                .collect::<Result<Vec<_>, _>>()?,
        }),
        tactic => tactic.clone(),
    })
}

fn instantiate_parameter(
    parameter: &FunctionParameter,
    substitution: &TypeSubstitution,
) -> Result<FunctionParameter, String> {
    let click_type = instantiate_click_type(parameter.click_type(), substitution)?;
    Ok(FunctionParameter {
        click_type,
        name: parameter.name.clone(),
        constant: parameter.constant,
        pointee_constant: parameter.pointee_constant,
        reference: false,
    })
}

fn instantiate_expression(
    expression: &SyntaxTerm,
    substitution: &TypeSubstitution,
) -> Result<SyntaxTerm, String> {
    let recurse = |expression: &SyntaxTerm| instantiate_expression(expression, substitution);
    Ok(match expression {
        SyntaxTerm::Proposition(proposition) => SyntaxTerm::Proposition(Box::new(
            instantiate_proposition(proposition, substitution)?,
        )),

        SyntaxTerm::Lambda {
            parameters,
            result,
            body,
        } => SyntaxTerm::Lambda {
            parameters: parameters
                .iter()
                .map(|(name, ty)| Ok((name.clone(), instantiate_click_type(ty, substitution)?)))
                .collect::<Result<_, String>>()?,
            result: instantiate_click_type(result, substitution)?,
            body: Box::new(recurse(body)?),
        },
        SyntaxTerm::Apply {
            function,
            arguments,
        } => SyntaxTerm::Apply {
            function: Box::new(recurse(function)?),
            arguments: arguments.iter().map(recurse).collect::<Result<_, _>>()?,
        },

        SyntaxTerm::TypeValue(ty) => {
            SyntaxTerm::TypeValue(Box::new(instantiate_click_type(ty, substitution)?))
        }
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => SyntaxTerm::AlgebraicConstructor {
            algebraic_type: instantiate_algebraic_type(algebraic_type, substitution)?,
            variant: variant.clone(),
            arguments: arguments
                .iter()
                .map(recurse)
                .collect::<Result<Vec<_>, _>>()?,
        },
        SyntaxTerm::AlgebraicVariable {
            name,
            algebraic_type,
            binder_index,
        } => SyntaxTerm::AlgebraicVariable {
            name: name.clone(),
            algebraic_type: instantiate_algebraic_type(algebraic_type, substitution)?,
            binder_index: *binder_index,
        },
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(recurse(scrutinee)?),
            arms: arms
                .iter()
                .map(|arm| {
                    Ok(AlgebraicMatchArm {
                        type_name: arm.type_name.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        body: recurse(&arm.body)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
        },
        SyntaxTerm::SequenceLiteral(elements) => {
            SyntaxTerm::SequenceLiteral(elements.iter().map(recurse).collect::<Result<_, _>>()?)
        }
        SyntaxTerm::SequenceConcat(left, right) => {
            SyntaxTerm::SequenceConcat(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::Old(inner) => SyntaxTerm::Old(Box::new(recurse(inner)?)),
        SyntaxTerm::Negate(inner) => SyntaxTerm::Negate(Box::new(recurse(inner)?)),
        SyntaxTerm::Package { form, operand } => {
            let form = match form {
                crate::surface::PackageForm::Project(target) => {
                    crate::surface::PackageForm::Project(Box::new(instantiate_click_type(
                        target,
                        substitution,
                    )?))
                }
                _ => form.clone(),
            };
            form.apply(recurse(operand)?)
        }
        SyntaxTerm::MachineContext(InterfaceType::Parameter(p), inner) => {
            let argument =
                instantiate_click_type(&ClickType::Parameter(p.name().to_owned()), substitution)?;
            let value = recurse(inner)?;
            match argument {
                ClickType::Program(ty) if integer_conversions::machine_integer_source_type(ty) => {
                    machine_context::annotate(ty, value)
                        .map_err(|e| e.diagnostic(&describe_interface_type(ty)).0)?
                }
                ClickType::Parameter(name)
                | ClickType::Algebraic(AlgebraicTypeApplication {
                    rigid: true, name, ..
                }) => SyntaxTerm::MachineContext(
                    InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(&name)),
                    Box::new(value),
                ),
                ClickType::Program(ty @ InterfaceType::Parameter(_)) => {
                    SyntaxTerm::MachineContext(ty, Box::new(value))
                }
                _ => {
                    return Err(format!(
                        "arithmetic requires the bound `{}: uintn`",
                        p.name()
                    ));
                }
            }
        }
        SyntaxTerm::MachineContext(ty, inner) => {
            SyntaxTerm::MachineContext(*ty, Box::new(recurse(inner)?))
        }
        SyntaxTerm::IntegerContext(inner) => SyntaxTerm::IntegerContext(Box::new(recurse(inner)?)),
        SyntaxTerm::TypeOf(inner) => SyntaxTerm::TypeOf(Box::new(recurse(inner)?)),
        SyntaxTerm::Exact(inner) => SyntaxTerm::Exact(Box::new(recurse(inner)?)),
        SyntaxTerm::At {
            selector,
            expression,
        } => SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(recurse(expression)?),
        },
        SyntaxTerm::Add(left, right) => {
            SyntaxTerm::Add(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::Subtract(left, right) => {
            SyntaxTerm::Subtract(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::Multiply(left, right) => {
            SyntaxTerm::Multiply(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::Divide(left, right) => {
            SyntaxTerm::Divide(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::Remainder(left, right) => {
            SyntaxTerm::Remainder(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::ShiftLeft(left, right) => {
            SyntaxTerm::ShiftLeft(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::RustShiftLeft(left, right) => {
            SyntaxTerm::RustShiftLeft(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::ShiftRight(left, right) => {
            SyntaxTerm::ShiftRight(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::RustShiftRight(left, right) => {
            SyntaxTerm::RustShiftRight(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::BitwiseAnd(left, right) => {
            SyntaxTerm::BitwiseAnd(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::BitwiseOr(left, right) => {
            SyntaxTerm::BitwiseOr(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::BitwiseXor(left, right) => {
            SyntaxTerm::BitwiseXor(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::Index(left, right) => {
            SyntaxTerm::Index(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxTerm::BitwiseNot(inner) => SyntaxTerm::BitwiseNot(Box::new(recurse(inner)?)),
        // Expanded rewrites may cast a conditional whose guard uses T.
        SyntaxTerm::CUnary { operand, op } => SyntaxTerm::CUnary {
            operand: Box::new(recurse(operand)?),
            op: op.clone(),
        },
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => SyntaxTerm::If {
            condition: Box::new(instantiate_proposition(condition, substitution)?),
            then_branch: Box::new(recurse(then_branch)?),
            else_branch: Box::new(recurse(else_branch)?),
        },
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => SyntaxTerm::RangeFold {
            start: Box::new(recurse(start)?),
            end: Box::new(recurse(end)?),
            initial: Box::new(recurse(initial)?),
            accumulator: accumulator.clone(),
            item: item.clone(),
            body: Box::new(recurse(body)?),
        },
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => SyntaxTerm::Let {
            name: name.clone(),
            click_type: click_type
                .as_ref()
                .map(|click_type| instantiate_click_type(click_type, substitution))
                .transpose()?,
            value: Box::new(recurse(value)?),
            body: Box::new(recurse(body)?),
        },
        SyntaxTerm::Call { name, arguments } => SyntaxTerm::Call {
            name: name.clone(),
            arguments: instantiate_arguments(arguments, substitution, recurse)?,
        },
        expression => expression.clone(),
    })
}

fn instantiate_proposition(
    proposition: &SyntaxProposition,
    substitution: &TypeSubstitution,
) -> Result<SyntaxProposition, String> {
    let expression = |expression: &SyntaxTerm| instantiate_expression(expression, substitution);
    let recurse =
        |proposition: &SyntaxProposition| instantiate_proposition(proposition, substitution);
    Ok(match proposition {
        SyntaxProposition::Value(value) => SyntaxProposition::Value(expression(value)?),

        SyntaxProposition::Comparison {
            operator,
            left,
            right,
        } => SyntaxProposition::Comparison {
            operator: *operator,
            left: expression(left)?,
            right: expression(right)?,
        },
        SyntaxProposition::FloatClassification {
            classification,
            expression: value,
        } => SyntaxProposition::FloatClassification {
            classification: *classification,
            expression: expression(value)?,
        },
        SyntaxProposition::Defined { expression: value } => SyntaxProposition::Defined {
            expression: expression(value)?,
        },
        SyntaxProposition::IsA { class, pointer } => SyntaxProposition::IsA {
            class: class.clone(),
            pointer: expression(pointer)?,
        },
        SyntaxProposition::At {
            selector,
            proposition,
        } => SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(recurse(proposition)?),
        },
        SyntaxProposition::And(left, right) => {
            SyntaxProposition::And(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxProposition::Or(left, right) => {
            SyntaxProposition::Or(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxProposition::Not(body) => SyntaxProposition::Not(Box::new(recurse(body)?)),
        SyntaxProposition::Implies(left, right) => {
            SyntaxProposition::Implies(Box::new(recurse(left)?), Box::new(recurse(right)?))
        }
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => SyntaxProposition::ForAll {
            click_type: instantiate_click_type(interface_type, substitution)?,
            name: name.clone(),
            written_name: written_name.clone(),
            body: Box::new(recurse(body)?),
        },
        SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => SyntaxProposition::Exists {
            click_type: instantiate_click_type(interface_type, substitution)?,
            name: name.clone(),
            written_name: written_name.clone(),
            body: Box::new(recurse(body)?),
        },
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            written_item,
            body,
        } => SyntaxProposition::RangeAll {
            start: expression(start)?,
            end: expression(end)?,
            item: item.clone(),
            written_item: written_item.clone(),
            body: Box::new(recurse(body)?),
        },
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            written_item,
            body,
        } => SyntaxProposition::RangeAny {
            start: expression(start)?,
            end: expression(end)?,
            item: item.clone(),
            written_item: written_item.clone(),
            body: Box::new(recurse(body)?),
        },
        SyntaxProposition::PredicateCall { name, arguments } => SyntaxProposition::PredicateCall {
            name: name.clone(),
            arguments: instantiate_arguments(arguments, substitution, expression)?,
        },
        proposition => proposition.clone(),
    })
}

#[cfg(test)]
mod explicit_call_tests {
    use super::*;

    #[test]
    fn a_logical_application_infers_the_imported_enum_argument() {
        use crate::kernel::{AlgebraicType, AlgebraicVariantType, TypeParameterName};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = InterfaceType::Parameter(TypeParameterName::intern("X")).ptr();
        let field = AlgebraicValueType::Program(pointer.to_kernel_type());
        let slot = AlgebraicType::with_imports(
            "Slot".into(),
            vec![field.clone()],
            vec![AlgebraicVariantType {
                name: "Full".into(),
                fields: vec![field],
            }]
            .into(),
            [],
        )
        .unwrap();
        let argument = ClickType::Program(InterfaceType::Parameter(TypeParameterName::of(&slot)));
        let parameter = ClickType::Algebraic(AlgebraicTypeApplication {
            name: "Slot".into(),
            arguments: vec![ClickType::Parameter("P".into())],
            rigid: false,
        });
        let allowed = BTreeSet::from(["P"]);
        let mut inferred = TypeSubstitution::new();
        unify_click_type(&parameter, &argument, &allowed, &mut inferred).unwrap();
        assert_eq!(inferred["P"], ClickType::Program(pointer));

        // `(Container<P>, P)` at a program slot, in either order, and
        // with an explicit type argument.
        let logical = click_type_from_algebraic_value_type(&slot.value_type());
        let p = ClickType::Parameter("P".into());
        let container = |ty| {
            ClickType::Algebraic(AlgebraicTypeApplication {
                rigid: false,
                name: "Container".into(),
                arguments: vec![ty],
            })
        };
        let outer = (container(p.clone()), container(logical.clone()));
        let inner = (p, argument.clone());
        for pairs in [[&outer, &inner], [&inner, &outer]] {
            let mut inferred = TypeSubstitution::new();
            for (pattern, actual) in pairs {
                unify_click_type(pattern, actual, &allowed, &mut inferred).unwrap();
            }
            assert_eq!(inferred["P"], logical);
        }
        let explicit = explicit_substitution(
            "function",
            "put",
            &["P".into()],
            std::slice::from_ref(&argument),
        )
        .unwrap();
        assert_eq!(explicit["P"], logical);

        let pointer_to = |parameter| ClickType::Program(InterfaceType::Parameter(parameter).ptr());
        let pattern = pointer_to(TypeParameterName::intern("P"));
        let actual = pointer_to(TypeParameterName::of(&slot));
        let mut inferred = TypeSubstitution::new();
        unify_click_type(&pattern, &actual, &allowed, &mut inferred).unwrap();
        assert_eq!(inferred["P"], argument);
        assert_eq!(instantiate_click_type(&pattern, &inferred).unwrap(), actual);

        let mut wrong =
            TypeSubstitution::from([("P".into(), ClickType::Program(InterfaceType::UInt32.ptr()))]);
        assert!(unify_click_type(&parameter, &argument, &allowed, &mut wrong).is_err());
    }

    #[test]
    fn explicit_generic_instances_raise_every_argument_in_declaration_order() {
        let _session = crate::kernel::VerificationSession::enter();
        let binders = vec!["Z".to_owned(), "A".to_owned()];
        let word = ClickType::Program(InterfaceType::UInt32);
        let element = InterfaceType::Parameter(crate::kernel::TypeParameterName::intern("X"));
        let rigid = ClickType::Algebraic(AlgebraicTypeApplication {
            name: "X".into(),
            arguments: vec![],
            rigid: true,
        });
        let nested = ClickType::Algebraic(AlgebraicTypeApplication {
            name: "List".into(),
            arguments: vec![rigid.clone()],
            rigid: false,
        });
        for other in [
            ClickType::Program(InterfaceType::Int32),
            ClickType::Integer,
            ClickType::Program(InterfaceType::UInt8.ptr()),
            ClickType::Program(element),
            ClickType::Program(element.ptr()),
            ClickType::Program(element.ptr().ptr()),
            ClickType::Program(element.ptr().ptr().ptr()),
            ClickType::type_value(),
            rigid,
            nested.clone(),
            tuples::click_type(vec![nested, word.clone()]),
        ] {
            let mut keys = Vec::new();
            for types in [[word.clone(), other.clone()], [other, word.clone()]] {
                let substitution =
                    explicit_substitution("function", "pick", &binders, &types).unwrap();
                let key = instance_name("pick", &binders, &substitution).unwrap();
                let (source, raised) =
                    raise_call(&key, Vec::new()).unwrap_or_else(|| panic!("{key}"));
                assert_eq!(source, "pick");
                assert_eq!(raised.types.as_ref(), &types);
                keys.push(key);
            }
            assert_ne!(keys[0], keys[1]);
        }
    }

    #[test]
    fn explicit_and_inferred_generic_calls_share_the_normalized_key() {
        use crate::languages::c::target::LongRank;
        let _session = crate::kernel::VerificationSession::enter();
        let binders = ["T".to_owned()];
        let parameter = ClickType::Parameter("T".into());
        let arg = ClickType::Program(InterfaceType::Int64(LongRank::Long));
        let alias = ClickType::Program(InterfaceType::Int64(LongRank::LongLong));
        let mut keys = Vec::new();
        for types in [vec![], vec![alias], vec![arg.clone()]] {
            let arguments =
                CallArguments::typed(types.into(), vec![SyntaxTerm::Binding("x".into())]);
            let substitution = infer_type_substitution(
                "function",
                "identity",
                &binders,
                [&parameter].into_iter(),
                &arguments,
                [Some(arg.clone())],
            )
            .unwrap();
            keys.push(instance_name("identity", &binders, &substitution).unwrap());
        }
        assert!(keys.iter().all(|key| key == "identity::<int64>"));
    }
}

#[cfg(test)]
mod theorem_statement_tests {
    use super::*;

    #[test]
    fn application_instantiates_clauses_but_omits_proof_and_proof_locations() {
        let file = crate::surface::parse("theorem identity<T>(x: T) { requires x == x; ensures x == x by { have x == x by close(); close(); } }").unwrap();
        let definition = &file.theorem_definitions()[0];
        let substitution = BTreeMap::from([("T".into(), ClickType::Program(InterfaceType::Int32))]);
        let declaration = instantiate_theorem(definition, &substitution).unwrap();
        let statement = instantiate_theorem_statement(definition, &substitution).unwrap();
        assert_eq!(declaration.parameters(), statement.parameters());
        assert_eq!(declaration.requires(), statement.requires());
        assert_eq!(
            declaration.ensures()[0].ensure(),
            statement.ensures()[0].ensure()
        );
        assert!(matches!(
            declaration.ensures()[0].proof(),
            SourceProof::Script(_)
        ));
        assert!(matches!(
            statement.ensures()[0].proof(),
            SourceProof::Default
        ));
        assert!(statement.parsed_body().proof_clauses.is_empty());
        assert!(statement.parsed_body().implicit_proofs.is_empty());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/generics.rs");
}
