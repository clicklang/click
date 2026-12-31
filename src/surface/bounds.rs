//! Pure bounds are selected by declaration and normalized logical type.
//! The module linker has already given each visible name a unique owner.
use super::*;
use crate::kernel::AlgebraicValueType;

mod dependencies;
mod instances;
pub(super) use instances::visit as visit_requirements;
use instances::{Implementation, InstanceTable};
mod laws;
pub(super) use dependencies::Dependencies;
pub(super) mod preconditions;
pub(super) use laws::{check_proofs, validate_laws};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Bound {
    pub parameter: String,
    pub parents: TypeBound,
    pub functions: BTreeSet<String>,
    /// The Boolean view of each opaque predicate, keyed by its slot.
    /// This shares its name and signature with the proposition declaration.
    pub predicates: BTreeMap<String, std::sync::Arc<FunctionEntry>>,
    pub laws: BTreeSet<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Instance {
    /// Empty for exact instances. Otherwise the slots of the receiver
    /// constructor, also the positional arguments of each implementation.
    pub type_parameters: Vec<String>,
    pub type_bounds: TypeBounds,
    pub ty: ClickType,
    pub functions: BTreeMap<String, String>,
    pub predicates: BTreeMap<String, String>,
    pub laws: BTreeMap<String, String>,
    /// The last local proof obligation in declaration order.
    pub sealed_after: Option<usize>,
    pub at: InstanceSite,
}

// A conflict names both declaration sites. Expanding a proof above an
// instance can move it without changing any binding or proof dependency.
// Retained replay also compares debug forms when renumbering fresh binders.
#[derive(Clone, Default)]
pub(super) struct InstanceSite(pub Option<SourcePosition>);

impl PartialEq for InstanceSite {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for InstanceSite {}

impl std::fmt::Debug for InstanceSite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("InstanceSite")
    }
}

/// Resource uses are parsed before all local and imported instances are
/// visible. Keep typed arguments until the ordinary bound checks run.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct ResourceBounds {
    /// Native template arguments must meet the source profile. A logical
    /// representation alone never certifies a Rust or C++ owner.
    pub native: bool,
    pub scopes: BTreeMap<String, TypeBounds>,
    pub uses: Vec<ResourceUse>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ResourceUse {
    pub kind: &'static str,
    pub site: InstanceSite,
    pub family: String,
    pub parameter: String,
    pub argument: ClickType,
    pub owner: Option<String>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Catalog {
    pub resources: ResourceBounds,
    /// Bounds that the source language supplies at an abstract program
    /// parameter. This evidence never applies to a logical type parameter.
    pub program_bounds: TypeBound,
    /// Per-binder evidence keyed by the compiler's scoped parameter name.
    pub program_parameters: TypeBounds,
    /// Program declarations can follow the instance which names them.
    /// Consumed when this module's contracts are linked.
    pub preconditions: BTreeMap<String, String>,
    /// Nominal program selections are local to this declaration pass.
    pub projections: std::sync::Arc<preconditions::Projections>,
    /// The immutable prelude is shared across linked modules.
    standard: Option<std::sync::Arc<Catalog>>,
    proof_order: BTreeMap<String, usize>,
    pub declarations: BTreeMap<String, Bound>,
    pub instances: BTreeMap<String, InstanceTable>,
}

/// A malformed bound or instance declaration is a type error in the source.
fn declaration_error(message: impl Into<String>) -> ClickError {
    ClickError::new(message).with_kind(ClickErrorKind::Type)
}

/// These bounds have no user declarations, members or law witnesses.
/// Only the verifier and source frontends supply their evidence.
pub(super) fn automatic(name: &str) -> bool {
    matches!(name, "Packable" | "Copy" | "TrivialDrop")
}

pub(super) fn builtin(name: &str) -> bool {
    automatic(name) || matches!(name, "uintn" | "intn")
}

// These two operations have no Click body or user binding. A native
// format supplies its width directly, including before its laws are proved.
fn native_width(owner: &str, slot: &str) -> bool {
    matches!(owner, "intn" | "uintn") && slot == "bits"
}

impl Catalog {
    pub fn for_source<'a>(
        resources: ResourceBounds,
        copy_parameters: impl Iterator<Item = &'a String>,
    ) -> Self {
        Self {
            resources,
            program_parameters: copy_parameters
                .map(|key| (key.clone(), TypeBound::from(["Copy".into()])))
                .collect(),
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(super) fn attach_standard_for_test(&mut self, standard: std::sync::Arc<Catalog>) {
        self.standard = Some(standard);
    }

    pub fn is_empty(&self) -> bool {
        self.standard.is_none()
            && self.declarations.is_empty()
            && self.instances.is_empty()
            && self.program_bounds.is_empty()
            && self.program_parameters.is_empty()
            && self.resources.scopes.is_empty()
    }

    pub fn resource_scope(&self, name: &str) -> &TypeBounds {
        self.resources.scopes.get(name).unwrap_or(&NO_TYPE_BOUNDS)
    }

    pub fn declaration(&self, name: &str) -> Option<&Bound> {
        self.declarations
            .get(name)
            .or_else(|| self.standard.as_ref()?.declarations.get(name))
    }

    pub fn observation(&self, name: &str) -> Option<&FunctionEntry> {
        let (owner, member) = name.split_once("::")?;
        self.declaration(owner)?
            .predicates
            .get(member)
            .map(AsRef::as_ref)
    }

    pub fn declare(&mut self, name: String, bound: Bound) -> Result<(), ClickError> {
        if self.declarations.insert(name.clone(), bound).is_some() {
            return Err(declaration_error(format!(
                "duplicate bound declaration `{name}`"
            )));
        }
        Ok(())
    }

    pub fn insert(&mut self, name: String, mut instance: Instance) -> Result<(), ClickError> {
        generics::normalize_argument(&mut instance.ty);
        self.instances
            .entry(name.clone())
            .or_default()
            .insert(&name, instance)
    }

    pub fn import(&mut self, source: &Self) -> Result<(), ClickError> {
        if self.standard.is_none() {
            self.standard = source.standard.clone();
        }
        self.program_bounds
            .extend(source.program_bounds.iter().cloned());
        for (name, bound) in &source.declarations {
            self.declare(name.clone(), bound.clone())?;
        }
        // Imported uses have already been checked in their own module.
        self.resources
            .scopes
            .extend(source.resources.scopes.clone());
        self.program_parameters
            .extend(source.program_parameters.clone());
        let offset = self.proof_order.len();
        self.proof_order.extend(
            source
                .proof_order
                .iter()
                .map(|(name, rank)| (name.clone(), rank + offset)),
        );
        for (name, table) in &source.instances {
            for instance in table.values() {
                let mut instance = instance.clone();
                instance.sealed_after = instance.sealed_after.map(|rank| rank + offset);
                self.insert(name.clone(), instance)?;
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub fn instance(&self, name: &str, ty: &ClickType) -> Result<&Instance, String> {
        self.visible_instance(name, ty, None)
    }

    pub(super) fn visible_instance<'a>(
        &'a self,
        name: &str,
        ty: &ClickType,
        imports: Option<&'a Self>,
    ) -> Result<&'a Instance, String> {
        instrumentation::record_deterministic_work(1);
        let tables = [Some(self), imports, self.standard.as_deref()]
            .map(|catalog| catalog?.instances.get(name));
        // Try the constructor first, before converting an open argument
        // to a concrete value type. Coherence forbids simultaneous hits.
        if let Some(instance) = tables.iter().flatten().find_map(|table| table.family(ty)) {
            return Ok(instance);
        }
        let missing = || {
            format!(
                "type `{}` has no instance of `{name}`",
                validation::describe_click_type(ty)
            )
        };
        let key = lowering::click_type_to_algebraic_value_type(ty).map_err(|_| missing())?;
        tables
            .iter()
            .flatten()
            .find_map(|table| table.exact(&key))
            .ok_or_else(missing)
    }
}

/// Resolve parents once at the declaration. A call forwards the selected
/// slot directly, regardless of the number of other bounds on its caller.
pub(super) fn resolve(
    file: &mut ClickFile,
    imports: Option<&ClickFile>,
    library: Option<&std::sync::Arc<Catalog>>,
) -> Result<(), ClickError> {
    preconditions::resolve(file, imports)?;
    if let Some(library) = library {
        for name in file.bounds.declarations.keys() {
            if library.declarations.contains_key(name) {
                return Err(ClickError::new(format!(
                    "cannot redeclare prelude bound `{name}`"
                )));
            }
        }
        std::sync::Arc::make_mut(&mut file.bounds).standard = Some(library.clone());
    }
    laws::prepare(file);
    let catalog = std::sync::Arc::make_mut(&mut file.bounds);
    let mut resources = std::mem::take(&mut catalog.resources);
    let mut program_parameters = std::mem::take(&mut catalog.program_parameters);
    let mut instances = std::mem::take(&mut catalog.instances);
    let visible = |name: &str| {
        file.bounds
            .declaration(name)
            .or_else(|| imports?.bounds.declarations.get(name))
            .ok_or_else(|| declaration_error(format!("unknown bound `{name}`")))
    };
    for (name, declaration) in &file.bounds.declarations {
        for parent in &declaration.parents {
            if !builtin(parent) && !visible(parent)?.parents.is_empty() {
                return Err(declaration_error(format!(
                    "bound `{name}` cannot extend `{parent}`: cyclic or nested parents"
                )));
            }
        }
    }
    for required in file
        .click_function_definitions
        .iter_mut()
        .map(|f| &mut f.type_bounds)
        .chain(
            file.predicate_definitions
                .iter_mut()
                .map(|p| &mut p.type_bounds),
        )
        .chain(
            file.theorem_definitions
                .iter_mut()
                .map(|t| &mut t.type_bounds),
        )
        .chain(resources.scopes.values_mut())
        .chain(std::iter::once(&mut program_parameters))
        .chain(
            instances
                .values_mut()
                .flat_map(|t| t.values_mut())
                .map(|i| &mut i.type_bounds),
        )
        .flat_map(|bounds| bounds.values_mut())
    {
        let mut parents = TypeBound::new();
        for name in required.iter() {
            if !builtin(name) {
                parents.extend(visible(name)?.parents.iter().cloned());
            }
        }
        required.extend(parents);
        if required.contains("Copy") {
            required.insert("TrivialDrop".into());
        }
        // A user bound may itself extend a native family. Expand that
        // family's fixed guarantees here, once on the declaration.
        if required.contains("uintn") || required.contains("intn") {
            required.insert("Packable".to_owned());
            if file.bounds.declaration("IntRange").is_some() {
                required.insert("IntRange".to_owned());
            }
        }
    }
    let catalog = std::sync::Arc::make_mut(&mut file.bounds);
    catalog.resources = resources;
    catalog.program_parameters = program_parameters;
    catalog.instances = instances;
    Ok(())
}

pub(super) fn check_parents(
    file: &ClickFile,
    local: &ClickFile,
    datatypes: &crate::kernel::DatatypeDeclarations,
) -> Result<(), ClickError> {
    for usage in &local.bounds.resources.uses {
        let required = &local.bounds.resource_scope(&usage.family)[&usage.parameter];
        let allowed = usage
            .owner
            .as_deref()
            .map_or(&NO_TYPE_BOUNDS, |name| local.bounds.resource_scope(name));
        generics::Evidence {
            catalog: &file.bounds,
            imports: None,
            allowed,
            source: Some(&local.bounds),
        }
        .check(required, &usage.argument, || Ok(datatypes))
        .map_err(|error| {
            let site = usage
                .site
                .0
                .as_ref()
                .map(|pos| format!("{pos}: "))
                .unwrap_or_default();
            declaration_error(format!("{site}{} `{}` {error}", usage.kind, usage.family))
        })?;
    }
    if local.bounds.instances.is_empty() {
        return Ok(());
    }
    let owned_types = local
        .algebraic_type_definitions
        .iter()
        .map(|ty| ty.name())
        .collect::<BTreeSet<_>>();
    for (name, table) in &local.bounds.instances {
        if file.bounds.program_bounds.contains(name) {
            return Err(declaration_error(format!(
                "the source language supplies instances of `{name}`"
            )));
        }
        let declaration = file
            .bounds
            .declaration(name)
            .ok_or_else(|| declaration_error(format!("unknown bound `{name}`")))?;
        for instance in table.values() {
            let ty = &instance.ty;
            if !local.bounds.declarations.contains_key(name)
                && !matches!(ty, ClickType::Algebraic(app) if owned_types.contains(app.name.as_str()))
            {
                return Err(declaration_error(format!(
                    "an instance of `{name}` must be declared by the owner of the bound or the type"
                )));
            }
            generics::check_requirements(
                &declaration.parents,
                ty,
                datatypes,
                &file.bounds,
                &instance.type_bounds,
            )
            .map_err(declaration_error)?;
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Operation {
    Function,
    Predicate,
}

impl Operation {
    fn declared(self, bound: &Bound, slot: &str) -> bool {
        match self {
            Self::Function => bound.functions.contains(slot),
            Self::Predicate => bound.predicates.contains_key(slot),
        }
    }
}

impl Catalog {
    /// A declaration selects a slot. A concrete type selects its checked
    /// binding. A forwarded parameter keeps the opaque member signature.
    fn select<'a, 'ty>(
        &'a self,
        kind: Operation,
        name: &str,
        argument: impl FnOnce(&str) -> Option<&'ty ClickType>,
        imports: Option<&'a Self>,
    ) -> Result<Option<Implementation<'a, 'ty>>, String> {
        let Some((owner, slot)) = name.split_once("::") else {
            return Ok(None);
        };
        let Some(bound) = self
            .declaration(owner)
            .or_else(|| imports?.declaration(owner))
        else {
            return Ok(None);
        };
        if !kind.declared(bound, slot) {
            return Ok(None);
        }
        let ty = argument(&bound.parameter)
            .ok_or_else(|| format!("missing type argument for `{name}`"))?;
        if native_width(owner, slot) || generics::forwarded_parameter(ty).is_some() {
            return Ok(None);
        }
        let instance = self.visible_instance(owner, ty, imports)?;
        let bindings = match kind {
            Operation::Function => &instance.functions,
            Operation::Predicate => &instance.predicates,
        };
        let target = bindings
            .get(slot)
            .ok_or_else(|| format!("missing operation `{name}`"))?;
        Ok(Some(Implementation {
            instance,
            name: target,
            arguments: instance.arguments(ty)?,
        }))
    }

    pub fn predicate_binding<'a, 'ty>(
        &'a self,
        imports: Option<&'a Self>,
        name: &str,
        substitution: &'ty generics::TypeSubstitution,
    ) -> Result<Option<Implementation<'a, 'ty>>, String> {
        self.select(Operation::Predicate, name, |p| substitution.get(p), imports)
    }

    pub fn has_laws(&self) -> bool {
        self.declarations.values().any(|b| !b.laws.is_empty())
            || self
                .instances
                .values()
                .flat_map(InstanceTable::values)
                .any(|i| !i.laws.is_empty())
    }

    pub fn has_predicate_instances(&self) -> bool {
        self.instances
            .values()
            .flat_map(|table| table.values())
            .any(|instance| !instance.predicates.is_empty())
    }
}

pub(super) fn select_function(
    env: &ClickFunctionEnvironment,
    member: &ClickFunctionDefinition,
    substitution: &generics::TypeSubstitution,
) -> Result<ClickFunctionDefinition, String> {
    if env.bounds.observation(member.name()).is_some() {
        // Only a forwarded predicate has an uninterpreted truth value.
        // A concrete application must go through its selected predicate,
        // including any memory observation in that definition.
        if env
            .bounds
            .predicate_binding(None, member.name(), substitution)?
            .is_some()
        {
            return Err(format!(
                "use the concrete predicate `{}` as a proposition",
                member.name()
            ));
        }
    } else if let Some(binding) = env.bounds.select(
        Operation::Function,
        member.name(),
        |p| substitution.get(p),
        None,
    )? && binding.name != "to_integer"
    {
        let name = binding.name;
        let actual = env
            .get(name)
            .ok_or_else(|| format!("unknown operation `{name}`"))?;
        return generics::instantiate_function(
            actual,
            &binding.substitution(actual.type_parameters())?,
        );
    }
    generics::instantiate_function(member, substitution)
}

impl PredicateDefinition {
    /// At an abstract type the truth value is an uninterpreted observation.
    /// Reuse the value-call representation for all first-order argument
    /// sorts, including mathematical integers and algebraic values.
    pub(super) fn opaque_observation(&self) -> ClickFunctionDefinition {
        debug_assert!(self.body().is_none());
        ClickFunctionDefinition {
            name: self.name.clone(),
            type_parameters: self.type_parameters.clone(),
            type_bounds: self.type_bounds.clone(),
            parameters: self.parameters.clone(),
            return_type: ClickType::Program(InterfaceType::Bool),
            return_object_class: None,
            decreases: None,
            body: None,
        }
    }
}

pub(super) fn select_predicate(
    env: SpecDefinitions<'_>,
    member: &PredicateDefinition,
    substitution: &generics::TypeSubstitution,
) -> Result<PredicateDefinition, String> {
    if let Some(binding) =
        env.functions
            .bounds
            .predicate_binding(None, member.name(), substitution)?
    {
        let name = binding.name;
        let actual = env
            .predicates
            .get(name)
            .ok_or_else(|| format!("unknown predicate `{name}`"))?;
        return generics::instantiate_predicate(
            actual,
            &binding.substitution(actual.type_parameters())?,
        );
    }
    generics::instantiate_predicate(member, substitution)
}

fn parameter_types(parameters: &[FunctionParameter]) -> impl Iterator<Item = ClickType> + '_ {
    parameters.iter().map(|p| {
        let mut ty = p.click_type().clone();
        generics::normalize_argument(&mut ty);
        ty
    })
}

pub(super) fn validate_predicates(
    file: &ClickFile,
    local: &ClickFile,
    definitions: &BTreeMap<&str, &PredicateDefinition>,
) -> Result<(), ClickError> {
    for (owner, table) in &local.bounds.instances {
        let bound = file.bounds.declaration(owner).expect("checked bound");
        for instance in table.values() {
            for slot in instance.predicates.keys() {
                if !bound.predicates.contains_key(slot) {
                    return Err(declaration_error(format!(
                        "unknown predicate member `{owner}::{slot}`"
                    )));
                }
            }
            for slot in bound.predicates.keys() {
                let member = format!("{owner}::{slot}");
                let ty = &instance.ty;
                let name = instance.predicates.get(slot).ok_or_else(|| {
                    declaration_error(format!(
                        "missing predicate `{member}` for `{}`",
                        validation::describe_click_type(ty)
                    ))
                })?;
                let actual = definitions.get(name.as_str()).ok_or_else(|| {
                    declaration_error(format!("unknown predicate `{name}` for `{member}`"))
                })?;
                let witness =
                    instance.witness(name, actual.type_parameters(), &actual.type_bounds)?;
                let actual =
                    generics::instantiate_predicate(actual, &witness).map_err(declaration_error)?;
                let args =
                    generics::TypeSubstitution::from([(bound.parameter.clone(), ty.clone())]);
                let signature = definitions.get(member.as_str()).ok_or_else(|| {
                    declaration_error(format!("unknown predicate member `{member}`"))
                })?;
                let expected =
                    generics::instantiate_predicate(signature, &args).map_err(declaration_error)?;
                if actual.body().is_none()
                    || !parameter_types(actual.parameters())
                        .eq(parameter_types(expected.parameters()))
                {
                    return Err(declaration_error(format!(
                        "`{name}` must define the signature of `{member}` at `{}`",
                        validation::describe_click_type(ty)
                    )));
                }
            }
        }
    }
    Ok(())
}

pub(super) fn validate_functions(
    file: &ClickFile,
    local: &ClickFile,
    definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ClickError> {
    for (name, table) in &local.bounds.instances {
        let class = file.bounds.declaration(name).expect("checked bound");
        for instance in table.values() {
            let ty = &instance.ty;
            let args = generics::TypeSubstitution::from([(class.parameter.clone(), ty.clone())]);
            for slot in instance.functions.keys() {
                if !class.functions.contains(slot) {
                    return Err(ClickError::new(format!(
                        "unknown operation `{name}::{slot}`"
                    )));
                }
            }
            for slot in &class.functions {
                let qualified = format!("{name}::{slot}");
                if native_width(name, slot) {
                    if instance.functions.contains_key(slot) {
                        return Err(ClickError::new(format!(
                            "cannot override native operation `{qualified}`"
                        )));
                    }
                    continue;
                }
                let actual = instance.functions.get(slot).ok_or_else(|| {
                    ClickError::new(format!(
                        "missing operation `{qualified}` for `{}`",
                        validation::describe_click_type(ty)
                    ))
                })?;
                if actual == "to_integer"
                    && name == "IntRange"
                    && slot == "value"
                    && matches!(ty,ClickType::Program(p) if integer_conversions::machine_integer_source_type(*p))
                {
                    continue;
                }
                let implementation = definitions.get(actual.as_str()).ok_or_else(|| {
                    ClickError::new(format!(
                        "unknown implementation `{actual}` for `{qualified}`"
                    ))
                })?;
                let witness = instance.witness(
                    actual,
                    implementation.type_parameters(),
                    &implementation.type_bounds,
                )?;
                let implementation = generics::instantiate_function(implementation, &witness)
                    .map_err(declaration_error)?;
                let expected =
                    generics::instantiate_function(definitions[qualified.as_str()], &args)
                        .map_err(ClickError::new)?;
                let simple = |f: &ClickFunctionDefinition| {
                    let mut types = f
                        .parameters()
                        .iter()
                        .map(|p| p.click_type().clone())
                        .chain([f.return_type().clone()])
                        .collect::<Vec<_>>();
                    types.iter_mut().for_each(generics::normalize_argument);
                    types
                };
                if implementation.body().is_none() || simple(&implementation) != simple(&expected) {
                    return Err(ClickError::new(format!(
                        "`{actual}` must define the signature of `{qualified}` at `{}`",
                        validation::describe_click_type(ty)
                    )));
                }
                if !independent.contains(actual) {
                    return Err(ClickError::new(format!(
                        "`{qualified}` must be independent of memory, but `{actual}` can read it"
                    )));
                }
            }
        }
    }
    Ok(())
}

// A checked operation cannot acquire recursion by selecting an implementation.
// Include imported helpers reachable from each operation. Ordinary recursive
// functions continue to use the existing decreasing-argument check.
pub(super) fn check_implementation_cycles(
    catalog: &Catalog,
    definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
) -> Result<(), ClickError> {
    let mut pending = catalog
        .instances
        .values()
        .flat_map(InstanceTable::values)
        .flat_map(|instance| instance.functions.values())
        .filter_map(|name| definitions.get(name.as_str()).map(|f| f.name()))
        .collect::<Vec<_>>();
    if pending.is_empty() {
        return Ok(());
    }
    let mut graph = Dependencies::functions(catalog);
    for definition in definitions.values() {
        graph.declare(definition.name(), definition.type_parameters());
    }
    let mut visited = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if !visited.insert(name) {
            continue;
        }
        if let Some(body) = definitions[name].body() {
            validation::collect_operation_calls(
                validation::AnalysisInput::Term(body),
                name,
                &mut graph,
            )?;
            pending.extend(graph.edges[name].iter().copied());
        }
    }
    // Ordinary recursive helpers keep their existing decreases checks.
    // Reject precisely components with a selected implementation edge.
    let names = visited.into_iter().collect::<Vec<_>>();
    let slots = names
        .iter()
        .enumerate()
        .map(|(i, &name)| (name, i))
        .collect::<BTreeMap<_, _>>();
    let edges = names
        .iter()
        .map(|name| {
            graph.edges[name]
                .iter()
                .map(|to| slots[to])
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    for component in crate::kernel::strongly_connected_components(&edges) {
        let members = component.iter().map(|&i| names[i]).collect::<BTreeSet<_>>();
        if members.iter().any(|from| {
            graph.edges[from]
                .iter()
                .any(|to| members.contains(to) && graph.selected.contains(&(*from, *to)))
        }) {
            return Err(ClickError::new(format!(
                "circular operation definitions: {}",
                members.into_iter().collect::<Vec<_>>().join(", ")
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/bounds.rs");
}

#[cfg(test)]
mod tests {
    use super::*;
    mod conditional;

    fn project(declarations: &str, entry: &str) -> Result<ClickFile, ClickError> {
        let project = ClickProject::new(
            "client.click",
            [
                ClickModuleSource::new("bounds.click", declarations, []),
                ClickModuleSource::new(
                    "client.click",
                    format!("import \"bounds.click\";\n{entry}"),
                    ["bounds.click".to_owned()],
                ),
            ],
        );
        modules::resolve_click_project(&project, &[])
    }

    #[test]
    fn resource_checks_use_the_linked_catalog_and_their_own_binder() {
        let declarations = "bound Label<T> { function id(x: T) -> T; }
            function signed(x: int32) -> int32 { x }
            instance Label<int32> { function id = signed; }";
        let entry = "resource cell<K: Label>(x: K) { fact Label::id<K>(x) == x; }
            contract void Use(int32 x) { owns cell<int32>(x); }";
        project(declarations, entry).unwrap();
        for (source, expected) in [
            (entry.replace("int32", "uint32"), "no instance of `Label`"),
            (
                entry.replace("K: Label", "K"),
                "requires the bound `K: Label`",
            ),
            (
                entry.replace("K: Label", "K: Unknown"),
                "unknown bound `Unknown`",
            ),
        ] {
            let error = project(declarations, &source).unwrap_err();
            assert!(error.message().contains(expected), "{error}");
        }
    }

    #[test]
    fn nested_resource_bounds_use_the_enclosing_parameter() {
        let entry = "spec enum T { One, Two }
            abstract resource leaf<A: Packable>();
            resource wrapper<T: Packable>() { owns leaf<Option<T>>(); }";
        project("", entry).unwrap();
        let error = project("", &entry.replace("T: Packable", "T")).unwrap_err();
        assert!(error.message().contains("T: Packable"), "{error}");
    }

    #[test]
    fn replay_ignores_a_moved_instance_but_keeps_its_type() {
        let source = "bound Marker<T> {}\n\
            theorem identity(x: Integer) { ensures x == x; }\n\
            instance Marker<uint8> {}";
        let (session, _) = ProgramVerificationSession::new(source, &[]).unwrap();
        let expanded = source.replace("x == x;", "x == x by {\n close();\n }");
        let column = expanded.lines().nth(1).unwrap().find("ensures").unwrap() + 1;
        session.verify_at(&expanded, 2, column).unwrap();
        let changed = expanded.replace("Marker<uint8>", "Marker<uint16>");
        let error = session.verify_at(&changed, 2, column).unwrap_err();
        assert!(
            error.message().contains("outside the selected proof unit"),
            "{error}"
        );
    }

    #[test]
    fn imported_binder_accepts_an_instance_owned_by_the_client_type() {
        project(
            "bound Tag<T> {} function marked<T: Tag>(x: T) -> T { x }",
            "spec enum Local { A, B } instance Tag<Local> {}
             function client(x: Local) -> Local { marked(x) }",
        )
        .unwrap();
        let error = project(
            "bound Tag<T> {} spec enum Foreign { A, B }",
            "instance Tag<Foreign> {}",
        )
        .unwrap_err();
        assert!(
            error.message().contains("owner of the bound or the type"),
            "{error}"
        );
    }

    #[test]
    fn imported_operation_is_selected_in_the_client() {
        project(
            "bound Label<T> { function read(x: T) -> Integer; }",
            "spec enum Local { A, B } function zero(x: Local) -> Integer { 0 }
             instance Label<Local> { function read = zero; }
             function client(x: Local) -> Integer { Label::read(x) }",
        )
        .unwrap();
    }

    #[test]
    fn client_qualifies_a_member_of_an_imported_bound() {
        project(
            "bound Label<T> { function read(x: T) -> Integer; }",
            "spec enum Local { Unmarked, Marked }
             function local_label(x: Local) -> Integer { 3 }
             instance Label<Local> { function read = local_label; }
             function f(x: Local) -> Integer { Label::read(x) }
             function g<T: Label>(x: T) -> Integer { Label::read<T>(x) }",
        )
        .unwrap();
    }

    #[test]
    fn every_binding_is_checked_even_if_nobody_calls_it() {
        let prefix = "bound Label<T> { function read(x: T) -> Integer; }
                     function ok(x: int32) -> Integer { 0 }
                     function wrong(x: int32) -> int32 { x }
                     function generic<T>(x: T) -> T { x }";
        for (body, message) in [
            ("", "missing operation"),
            ("function read = absent;", "unknown implementation"),
            ("function read = wrong;", "must define the signature"),
            ("function read = generic;", "must define the signature"),
            ("function write = ok;", "unknown operation"),
            (
                "function read = ok; function read = ok;",
                "duplicate binding",
            ),
        ] {
            let src = format!("{prefix} instance Label<int32> {{ {body} }}");
            let error = parser::parse(&src).unwrap_err();
            assert!(error.message().contains(message), "{src}: {error}");
        }
        for (src, message) in [
            (
                "bound B<T> { function f(x: T) -> T; function f(y: T) -> T; }",
                "duplicate operation",
            ),
            ("bound B<T> { function f(x: T) -> T { x } }", "signature"),
        ] {
            let error = parser::parse(src).unwrap_err();
            assert!(error.message().contains(message), "{src}: {error}");
        }
    }

    #[test]
    fn law_declarations_add_no_global_theorems() {
        let source = "bound Void<T> { law impossible() { ensures 0 == 1; } }";
        let file = parser::parse(source).unwrap();
        let law = &file.theorem_definitions()[0];
        assert!(law.is_bound_law());
        assert!(!law.is_axiom() && !law.is_interface_export());
        assert!(!file.theorem_is_selected(law));
        assert!(
            verification::verify_click_theorems(source)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn incomplete_or_malformed_law_tables_are_rejected() {
        for (source, expected) in [
            (
                "bound B<T> { law f() { ensures 0 == 0; } } instance B<int32> {}",
                "missing proof of law",
            ),
            (
                "bound B<T> { law f() { ensures 0 == 0; } } instance B<int32> { law f = absent; }",
                "unknown theorem",
            ),
            (
                "bound B<T> {} instance B<int32> { law bad = absent; }",
                "unknown law",
            ),
            (
                "bound B<T> { law f() { ensures 0 == 0; } law f() { ensures 0 == 0; } }",
                "duplicate member",
            ),
            (
                "bound B<T> { function f() -> Integer; law f() { ensures 0 == 0; } }",
                "duplicate member",
            ),
            (
                "bound B<T> { law f() { ensures 0 == 0 by { close(); } } }",
                "without a proof",
            ),
            (
                "bound B<T> { law f(x: T) { ensures x == x; } } instance B<int32> { law f = one; law f = two; }",
                "duplicate binding",
            ),
        ] {
            let error = parser::parse(source).unwrap_err();
            assert!(error.message().contains(expected), "{source}: {error}");
        }
    }

    #[test]
    fn imported_laws_are_proved_in_the_type_owners_module() {
        project(
            "bound Tag<T> { function id(x:T) -> T; law same(x:T) { ensures id(x) == x; } }",
            "spec enum Local { A, B } function same(x:Local) -> Local { x }
             theorem proof(x:Local) { ensures same(x) == x by { reveal(same(x)); close(); } }
             instance Tag<Local> { function id = same; law same = proof; }",
        )
        .unwrap();
    }

    #[test]
    fn a_library_bound_only_qualifies_names_where_visible() {
        parser::parse("spec enum Destruct { Good, Bad }
            theorem probe(x: Destruct) { requires x == Destruct::Good; ensures x != Destruct::Bad; }").unwrap();
        let error = parser::parse(
            "import click::rust::destruct;
            theorem probe<T: Destruct>(x: T) { requires Destruct::missing<T>(x); ensures true; }",
        )
        .unwrap_err();
        assert!(
            error
                .message()
                .contains("unknown generic predicate `Destruct::missing`"),
            "{error}"
        );
    }

    #[test]
    fn predicate_members_select_in_the_callers_module() {
        let interface = "bound Label<T> { predicate valid(value: T); }
             predicate accepted<T: Label>(x: T) { Label::valid<T>(x) }";
        let entry = "spec enum Tag { A, B }
             predicate marked(x: Tag) { x == Tag::A }
             instance Label<Tag> { predicate valid = marked; }
             theorem test(x: Tag) {
                requires accepted(x);
                ensures Label::valid(x) by { reveal(accepted(x)); close(); }
             }";
        project(interface, entry).unwrap();
        let recursive = entry.replace("x == Tag::A", "not accepted(x)");
        let error = project(interface, &recursive).unwrap_err();
        assert!(error.message().contains("recursive predicate"), "{error}");
    }

    #[cfg(not(feature = "fast-gate"))]
    #[test]
    #[ignore = "nightly: 0.82s in parallel across imports"]
    fn predicate_dependencies_follow_the_receivers_passed_to_helpers() {
        let interface = "bound Release<T> { predicate ready(x: T); }
            predicate forward<U: Release>(v: U) { Release::ready(v) }";
        let client = "spec enum Maybe<T> { None, Some(T) }
            predicate ready_if_present<U: Release>(x: Maybe<U>) {
                match x { Maybe::None => true, Maybe::Some(y) => Release::ready(y), }
            }
            spec enum Flag { Clear, Set }
            predicate set(x: Flag) { x == Flag::Set }
            instance Release<Flag> { predicate ready = set; }
            predicate present(x: Maybe<Flag>) { ready_if_present(x) }
            instance Release<Maybe<Flag>> { predicate ready = present; }";
        for call in ["ready_if_present(x)", "ready_if_present<Flag>(x)"] {
            let client = client.replace("ready_if_present(x)", call);
            project(interface, &client).unwrap();
            // The inner owner really does depend on the outer one here.
            let cycle =
                client.replace("x == Flag::Set", "not forward<Maybe<Flag>>(Maybe::Some(x))");
            let error = project(interface, &cycle).unwrap_err();
            assert!(error.message().contains("recursive predicate"), "{error}");
        }
    }

    #[test]
    fn contract_projections_follow_only_the_selected_instance() {
        let source = "bound Release<T> { predicate ok(x: T); }
            instance Release<int32> { predicate ok = requires(first); }
            instance Release<uint32> { predicate ok = requires(other); }
            extern void first(int32 t) { requires Release::ok<uint32>(7u32); ensures true; }
            extern void other(uint32 u) { requires u > 0; ensures true; }";
        for suffix in ["", " == true"] {
            let source = source.replace("(7u32)", &format!("(7u32){suffix}"));
            parser::parse(&source).unwrap();
            let cycle = source.replace("u > 0", "not Release::ok<int32>(42)");
            let error = parser::parse(&cycle).unwrap_err();
            assert!(error.message().contains("recursive predicate"), "{error}");
        }
    }

    #[test]
    fn a_predicate_in_a_law_must_not_read_through_its_argument() {
        let source = "bound Release<T> { predicate allowed(value: T); }
            bound Child<T> extends Release<T> {
                law accept(x: T) { ensures Release::allowed(x); }
            }
            predicate checked(p: int32*) { *p > 0 }
            predicate positive(p: int32*) { checked(p) }
            theorem bad(p: int32*) { ensures positive(p); }
            instance Release<int32*> { predicate allowed = positive; }
            instance Child<int32*> { law accept = bad; }";
        for condition in ["allowed(x)", "allowed(x) == true"] {
            let error = parser::parse(&source.replace("allowed(x)", condition)).unwrap_err();
            assert!(error.message().contains("`checked` can read it"), "{error}");
        }
    }

    #[test]
    fn reject_unavailable_or_mistyped_predicate_members() {
        let declaration = "bound Release<T> { predicate allowed(value: T); }
            predicate positive(x: int32) { x > 0 }";
        for (client, expected) in [
            ("instance Release<int32> {}", "missing predicate"),
            (
                "instance Release<int32> { predicate other = positive; }",
                "unknown predicate member",
            ),
            (
                "instance Release<int32> { predicate allowed = unknown; }",
                "unknown predicate",
            ),
            (
                "instance Release<uint32> { predicate allowed = positive; }",
                "must define the signature",
            ),
            (
                "instance Release<int32> { predicate allowed = requires(unknown); }",
                "unknown contract",
            ),
            (
                "predicate test<T>(x: T) { Release::allowed<T>(x) }",
                "T: Release",
            ),
            (
                "predicate test(x: int32) { Release::allowed(x) }",
                "no instance",
            ),
            (
                "predicate negative(x: int32) { Release::allowed(x) == false }
                 instance Release<int32> { predicate allowed = negative; }",
                "recursive predicate",
            ),
            (
                "predicate negative(x: int32) { not test(x) }
                 function test<T: Release>(x: T) -> Bool { Release::allowed(x) }
                 instance Release<int32> { predicate allowed = negative; }",
                "cannot call predicate",
            ),
            (
                "bound Double<T> { predicate valid(x: T); function valid(x: T) -> Bool; }",
                "duplicate operation",
            ),
            (
                "bound Double<T> { function valid(x: T) -> Bool; predicate valid(x: T); }",
                "duplicate operation",
            ),
            (
                "bound Double<T> { predicate valid(x: T); law valid() { ensures true; } }",
                "duplicate member",
            ),
            (
                "instance Release<int32> { predicate allowed = positive; predicate allowed = positive; }",
                "duplicate binding",
            ),
            (
                "instance Release<int32> { predicate allowed = positive; } instance Release<int32> { predicate allowed = positive; }",
                "conflicting instances",
            ),
        ] {
            let error = parser::parse(&format!("{declaration} {client}")).unwrap_err();
            assert!(error.message().contains(expected), "{client}: {error}");
        }
    }

    #[test]
    fn malformed_bounds_are_refused_before_any_calls() {
        for (source, expected) in [
            ("bound B<T> extends B<T> {}", "cyclic"),
            (
                "bound B<T> extends C<T> {} bound C<T> extends B<T> {}",
                "cyclic",
            ),
            ("bound B<T> extends C<T>, C<T> {}", "duplicate parent"),
            ("bound B<T> extends Missing<T> {}", "unknown bound"),
            (
                "theorem f<T: Missing>() { ensures 0 == 0; }",
                "unknown bound",
            ),
            ("bound B<T> {} instance B<Missing> {}", "unknown"),
            ("bound uintn<T> {}", "built-in"),
            ("instance Packable<uint32> {}", "built-in"),
            ("bound Copy<T> {}", "built-in"),
            ("bound TrivialDrop<T> {}", "built-in"),
            ("instance Copy<uint32> {}", "built-in"),
            ("instance TrivialDrop<uint32> {}", "built-in"),
            (
                "function f<T: Packable + Packable>(x: T) -> T { x }",
                "duplicate bound",
            ),
        ] {
            let error = parser::parse(source).unwrap_err();
            assert!(error.message().contains(expected), "{source}: {error}");
        }
    }
}
