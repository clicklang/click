use super::*;

const MAX_IMPORT_CHAIN: usize = 256;

/// Resolves and validates a graph of already-loaded canonical modules.
///
/// Filesystem policy belongs to the CLI loader. This layer consumes immutable
/// module identities and sources, parses every reachable module once, checks
/// each module against only its own import closure, and returns the entry's
/// declaration environment with imported proof bodies left unselected.
pub fn resolve_click_project(
    project: &ClickProject,
    c_sources: &[(&str, &str)],
) -> Result<ClickFile, ClickError> {
    let entry_source = project
        .entry_source()
        .ok_or_else(|| ClickError::new(format!("missing entry module `{}`", project.entry())))?;
    let source_context =
        verification::ProgramSourceContext::bundle(c_sources).with_click_project(project);
    let layouts = verification::parse_c_layouts_for_target(
        entry_source,
        &source_context,
        super::selected_project_c_target(project)?,
    )?;
    resolve_click_project_with_layouts(project, "", layouts)
}

pub(in crate::surface) fn resolve_click_project_with_layouts(
    project: &ClickProject,
    library_contracts: &str,
    layouts: parser::ProgramLayouts,
) -> Result<ClickFile, ClickError> {
    resolve_modules(project, library_contracts, layouts, None)
}

/// The checked imports for one immutable frontend environment. Entry
/// selection, interfaces supplied to the entry and field numbers are linked
/// afresh. The declarations themselves carry no proof or session state.
#[derive(Default)]
pub(in crate::surface) struct CheckedImports {
    modules: BTreeMap<String, CheckedImport>,
}

struct CheckedImport {
    module: CheckedModule,
    // Only a reusable import needs to retain its source and charge.
    reuse: Option<(ClickModuleSource, usize)>,
}

pub(in crate::surface) fn resolve_modules(
    project: &ClickProject,
    library_contracts: &str,
    mut layouts: parser::ProgramLayouts,
    mut shared: Option<&mut CheckedImports>,
) -> Result<ClickFile, ClickError> {
    let library_contracts = layouts.take_interface_catalog(library_contracts);
    let modules = project
        .modules()
        .iter()
        .map(|module| (module.identity().to_string(), module))
        .collect::<BTreeMap<_, _>>();
    if modules.len() != project.modules().len() {
        return Err(ClickError::new("duplicate canonical Click module identity"));
    }
    let mut states = BTreeMap::<String, VisitState>::new();
    let mut stack = Vec::new();
    let mut order = Vec::new();
    visit_module(
        project.entry(),
        &modules,
        &mut states,
        &mut stack,
        &mut order,
    )?;

    let reachable = order.iter().cloned().collect::<BTreeSet<_>>();
    if reachable.len() != modules.len() {
        let unrelated = modules
            .keys()
            .filter(|identity| !reachable.contains(*identity))
            .take(8)
            .cloned()
            .collect::<Vec<_>>();
        return Err(ClickError::new(format!(
            "module input contains unreachable file(s): {}",
            unrelated.join(", ")
        )));
    }

    // Each cached import has its entire closure in the same table. Check
    // every supplied source (including its ordered edges) before any hit.
    // An edit to a leaf thus invalidates its importers as well.
    let mut checked = shared
        .as_deref_mut()
        .map(std::mem::take)
        .unwrap_or_default();
    if !checked.modules.is_empty()
        && project.modules().iter().any(|source| {
            checked
                .modules
                .get(source.identity())
                .and_then(|old| old.reuse.as_ref())
                .is_some_and(|(old, _)| old != source)
        })
    {
        checked.modules.clear();
    } else {
        // Keep only the preceding sidecar's reachable imports per layout.
        // A stream of unrelated entries must not accumulate declarations.
        checked
            .modules
            .retain(|id, _| id != project.entry() && reachable.contains(id));
    }
    let library_before = shared.as_ref().map(|_| validation::library_setup_count());
    // A module can see only its own imports, never an unrelated module
    // that happened to finish first.
    let mut entry_combined = None;
    for identity in &order {
        let entry = identity == project.entry();
        if !entry
            && let Some((_, work)) = checked
                .modules
                .get(identity)
                .and_then(|old| old.reuse.as_ref())
        {
            charge_verification_work(*work)?;
            continue;
        }
        let ids = transitive_imports(identity, &modules)?;
        let imports = ids
            .iter()
            .map(|id| (id.as_str(), &checked.modules[id].module))
            .collect::<Vec<_>>();
        let catalog = library_contracts.as_deref().filter(|_| entry);
        layouts.dependency = !entry;
        // A hit must not change the charge of a later module by leaving
        // that module's kernel memos cold.
        let _session = shared
            .as_ref()
            .map(|_| crate::kernel::VerificationSession::enter());
        let check = || check_module(modules[identity], &imports, &layouts, catalog);
        if entry {
            entry_combined = Some(check()?.1);
        } else {
            let (module, reuse) = if shared.is_some() {
                let (result, work) = instrumentation::measure_deterministic_work(check);
                (result?.0, Some((modules[identity].clone(), work)))
            } else {
                (check()?.0, None)
            };
            checked
                .modules
                .insert(identity.clone(), CheckedImport { module, reuse });
        }
    }

    // The entry reaches the entire project. Allocate symbolic fields once,
    // in canonical link order, so siblings never share a binder's variables.
    let mut combined = entry_combined.expect("the entry module is resolved");
    lowering::check_resource_field_schemas(&mut combined).map_err(module_type_error)?;
    // Expansion, validation, and field schemas do not read these overrides.
    if let Some(profile) = project.c_profile() {
        if let Some(target) = profile.target {
            combined.c_target = Some(target);
        }
        if let Some(runtime) = profile.runtime {
            combined.thread_runtime = runtime;
        }
    }
    reject_theorem_justification_cycles(&combined)?;
    // Publish only successful, complete closures. A one-time charge for
    // library initialization must never be billed to another sidecar.
    if let Some(saved) = shared
        && library_before == Some(validation::library_setup_count())
    {
        *saved = checked;
    }
    Ok(combined)
}

/// A module publishes only its own expanded declarations. The import graph
/// supplies its dependencies once, even along both arms of a diamond.
/// The entry's proof selection and symbolic field variables belong to the
/// linked file, never to a reusable dependency.
struct CheckedModule {
    declarations: ClickFile,
    models: parser::ObjectModels,
}

/// The unit of work for one node. All inputs are immutable and the result
/// is published only after checking in the defining module's namespace.
fn check_module(
    module: &ClickModuleSource,
    imports: &[(&str, &CheckedModule)],
    layouts: &parser::ProgramLayouts,
    catalog: Option<&str>,
) -> Result<(CheckedModule, ClickFile), ClickError> {
    let identity = module.identity();
    let (local, models) = parse_module(module, imports, layouts, catalog)?;
    let mut combined = merge_imports(imports, identity, &local)?;
    let mut local =
        validation::expand_module_declarations(local, &combined, &layouts.function_locals)
            .map_err(module_type_error)?;
    lowering::elaborate_module_range_types(&mut local, combined.algebraic_type_definitions());
    append_declarations(&mut combined, identity, &local, &local.verify_interfaces)?;
    if let Some(missing) = local
        .verify_interfaces
        .difference(&combined.verify_interfaces)
        .next()
    {
        let mut message =
            format!("`verify {missing};` requires an imported .interface.click function");
        if local.source_language() == crate::languages::SourceLanguage::Rust
            && !layouts.function_locals.is_empty()
            && !layouts.function_locals.contains_key(missing)
        {
            message.push_str(
                " with a signature in the Rust capture. If only an opaque helper calls it, also select the helper or add the function to the crate roots, then recapture.",
            );
        }
        return Err(ClickError::new(message).with_kind(ClickErrorKind::Type));
    }
    validation::validate_module_definitions(&combined, &local).map_err(|error| {
        module_type_error(error.with_context(format!("while checking module `{identity}`")))
    })?;
    crate::surface::clear_ambient_proof_source();
    Ok((
        CheckedModule {
            declarations: local,
            models,
        },
        combined,
    ))
}

/// Give the parser signatures and object models from exactly the same
/// dependencies that will be visible during expansion and validation.
fn parse_module(
    module: &ClickModuleSource,
    imports: &[(&str, &CheckedModule)],
    layouts: &parser::ProgramLayouts,
    catalog: Option<&str>,
) -> Result<(ClickFile, parser::ObjectModels), ClickError> {
    let identity = module.identity();
    let files = imports
        .iter()
        .map(|(_, dependency)| &dependency.declarations);
    let imported_algebraic_types = files
        .clone()
        .flat_map(|file| file.algebraic_type_definitions().iter().cloned())
        .collect::<Vec<_>>();
    let imported_integer_functions = files
        .clone()
        .flat_map(|file| file.click_function_definitions())
        .filter(|function| *function.return_type() == ClickType::Integer)
        .map(|function| function.name().to_string())
        .collect::<BTreeSet<_>>();
    let imported_proposition_functions = files
        .clone()
        .flat_map(|file| file.click_function_definitions())
        .filter(|function| *function.return_type() == ClickType::Proposition)
        .map(|function| function.name().to_string())
        .collect::<BTreeSet<_>>();
    let imported_pointer_functions = files
        .clone()
        .flat_map(|file| file.click_function_definitions())
        .filter(|function| match function.return_type() {
            ClickType::Program(interface_type) => {
                interface_type.is_pointer()
                    || matches!(
                        interface_type,
                        InterfaceType::Pointer(interned!(InterfaceType::Parameter(_)))
                    )
            }
            _ => false,
        })
        .map(|function| function.name().to_string())
        .collect::<BTreeSet<_>>();
    // Imported and local headers put each argument in the same context.
    let imported_signature_positions = files
        .clone()
        .flat_map(|file| {
            file.click_function_definitions()
                .iter()
                .map(|f| {
                    (
                        f.name(),
                        f.type_parameters(),
                        f.parameters(),
                        Some(f.return_type()),
                    )
                })
                .chain(
                    file.theorem_definitions()
                        .iter()
                        .map(|t| (t.name(), t.type_parameters(), t.parameters(), None)),
                )
                .chain(
                    file.predicate_definitions()
                        .iter()
                        .map(|p| (p.name(), p.type_parameters(), p.parameters(), None)),
                )
        })
        .filter_map(|(name, binders, parameters, result)| {
            parser::SignaturePositions::imported(binders, parameters, result)
                .map(|positions| (name.to_string(), positions))
        })
        .collect::<BTreeMap<_, _>>();
    let imported_callees = files
        .clone()
        .flat_map(|file| {
            file.function_blocks()
                .iter()
                .map(parser::ImportedCallee::Function)
                .chain(
                    file.binding_contracts
                        .written
                        .iter()
                        .map(|(contract, block)| {
                            parser::ImportedCallee::ReferenceBinding(contract, block)
                        }),
                )
                .chain(
                    file.tactic_definitions()
                        .iter()
                        .map(parser::ImportedCallee::Tactic),
                )
                .chain(
                    file.contract_definitions()
                        .iter()
                        .map(parser::ImportedCallee::Contract),
                )
        })
        .collect::<Vec<_>>();
    let imported_resources = files
        .clone()
        .flat_map(|file| file.resource_definitions().iter())
        .collect::<Vec<_>>();
    let imported_declarations = files
        .clone()
        .flat_map(module_declarations)
        .collect::<Vec<_>>();
    let imported_c_library_values = files
        .clone()
        .flat_map(|file| file.c_library_values.iter())
        .map(|(name, declaration)| (name.clone(), declaration.clone()))
        .collect();
    let mut imported_models = parser::ObjectModels::default();
    for (_, dependency) in imports {
        imported_models.import(&dependency.models);
    }
    let (mut local, models) = parser::parse_file_items_for_module(
        module.source(),
        identity,
        module.line_offset(),
        &imported_algebraic_types,
        &imported_callees,
        &imported_resources,
        &imported_declarations,
        &imported_integer_functions,
        &imported_proposition_functions,
        &imported_pointer_functions,
        &imported_signature_positions,
        imported_c_library_values,
        layouts.clone(),
        catalog,
        &imported_models,
    )?;
    if local.imports().len() != module.imports().len() {
        return Err(ClickError::new(format!(
            "module `{identity}` resolved {} imports but its source declares {}",
            module.imports().len(),
            local.imports().len()
        )));
    }
    assign_local_owners(&mut local, identity)?;
    if !layouts.dependency {
        imported_models.assign_program_owners(&mut local);
    }
    Ok((local, models))
}

fn module_type_error(error: ClickError) -> ClickError {
    error
        .with_kind(ClickErrorKind::Type)
        .located_by_ambient_declaration()
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum VisitState {
    Visiting,
    Complete,
}

/// The top-level declarations of a parsed user module, which a module
/// importing it binds as its own ([`names::SymbolTable::import_declarations`]).
fn module_declarations(
    file: &ClickFile,
) -> impl Iterator<Item = (names::DeclarationKind, String)> + '_ {
    use names::DeclarationKind;
    let named = |kind: DeclarationKind| move |name: &str| (kind, name.to_string());
    file.theorem_definitions()
        .iter()
        .map(|theorem| theorem.name())
        .map(named(DeclarationKind::Theorem))
        .chain(
            file.click_function_definitions()
                .iter()
                .map(|function| function.name())
                .map(named(DeclarationKind::Function)),
        )
        .chain(
            file.predicate_definitions()
                .iter()
                .map(|predicate| predicate.name())
                .map(named(DeclarationKind::Predicate)),
        )
        .chain(
            file.resource_definitions()
                .iter()
                .map(|resource| resource.name())
                .map(named(DeclarationKind::Resource)),
        )
        .chain(
            file.algebraic_type_definitions()
                .iter()
                .map(|enumeration| enumeration.name())
                .map(named(DeclarationKind::Enum)),
        )
        .chain(
            file.tactic_definitions()
                .iter()
                .map(|tactic| tactic.name())
                .map(named(DeclarationKind::Tactic)),
        )
        .chain(
            file.contract_definitions()
                .iter()
                .map(|contract| contract.name())
                .map(named(DeclarationKind::Contract)),
        )
}

fn visit_module(
    identity: &str,
    modules: &BTreeMap<String, &ClickModuleSource>,
    states: &mut BTreeMap<String, VisitState>,
    stack: &mut Vec<String>,
    order: &mut Vec<String>,
) -> Result<(), ClickError> {
    match states.get(identity) {
        Some(VisitState::Complete) => return Ok(()),
        Some(VisitState::Visiting) => {
            let start = stack.iter().position(|item| item == identity).unwrap_or(0);
            let mut cycle = stack[start..].to_vec();
            cycle.push(identity.to_string());
            return Err(ClickError::new(format!(
                "Click import cycle: {}",
                bounded_chain(&cycle)
            )));
        }
        None => {}
    }
    if stack.len() >= MAX_IMPORT_CHAIN {
        return Err(ClickError::new(format!(
            "Click import chain exceeds {MAX_IMPORT_CHAIN} modules: {}",
            bounded_chain(stack)
        )));
    }
    let module = modules
        .get(identity)
        .ok_or_else(|| ClickError::new(format!("missing loaded Click module `{identity}`")))?;
    states.insert(identity.to_string(), VisitState::Visiting);
    stack.push(identity.to_string());
    let mut imports = module.imports().to_vec();
    imports.sort();
    imports.dedup();
    for imported in imports {
        visit_module(&imported, modules, states, stack, order)?;
    }
    stack.pop();
    states.insert(identity.to_string(), VisitState::Complete);
    order.push(identity.to_string());
    Ok(())
}

fn bounded_chain(chain: &[String]) -> String {
    const SHOWN: usize = 12;
    if chain.len() <= SHOWN {
        return chain.join(" -> ");
    }
    format!(
        "{} -> ... {} more",
        chain[..SHOWN].join(" -> "),
        chain.len() - SHOWN
    )
}

fn transitive_imports(
    identity: &str,
    modules: &BTreeMap<String, &ClickModuleSource>,
) -> Result<Vec<String>, ClickError> {
    let mut seen = BTreeSet::new();
    let mut pending = modules
        .get(identity)
        .ok_or_else(|| ClickError::new(format!("missing loaded Click module `{identity}`")))?
        .imports()
        .to_vec();
    while let Some(next) = pending.pop() {
        if !seen.insert(next.clone()) {
            continue;
        }
        let module = modules
            .get(&next)
            .ok_or_else(|| ClickError::new(format!("missing loaded Click module `{next}`")))?;
        pending.extend(module.imports().iter().cloned());
    }
    Ok(seen.into_iter().collect())
}

fn local_identities(file: &ClickFile) -> Vec<DeclarationIdentity> {
    file.algebraic_type_definitions()
        .iter()
        .map(|definition| DeclarationIdentity::AlgebraicType(definition.name().to_string()))
        .chain(
            file.predicate_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Predicate(definition.name().to_string())),
        )
        .chain(
            file.click_function_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Function(definition.name().to_string())),
        )
        .chain(
            file.resource_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Resource(definition.name().to_string())),
        )
        .chain(
            file.theorem_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Theorem(definition.name().to_string())),
        )
        .chain(
            file.contract_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Contract(definition.name().to_string())),
        )
        .chain(file.function_blocks().iter().map(|definition| {
            DeclarationIdentity::ProgramFunction(definition.signature().name().to_string())
        }))
        .chain(
            file.c_library_values
                .keys()
                .cloned()
                .map(DeclarationIdentity::CLibraryValue),
        )
        .chain(
            file.tactic_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Tactic(definition.name().to_string())),
        )
        .collect()
}

fn assign_local_owners(file: &mut ClickFile, identity: &str) -> Result<(), ClickError> {
    for declaration in local_identities(file) {
        if file
            .declaration_owners
            .insert(declaration.clone(), identity.to_string())
            .is_some()
        {
            return Err(ClickError::new(format!(
                "duplicate declaration of {declaration} in module `{identity}`"
            ))
            .with_kind(ClickErrorKind::Type));
        }
    }
    file.entry_module = Some(identity.to_string());
    Ok(())
}

/// Build the import environment in canonical order, checking conflicts
/// before expanding the local declarations against it.
fn merge_imports(
    imported: &[(&str, &CheckedModule)],
    entry: &str,
    own: &ClickFile,
) -> Result<ClickFile, ClickError> {
    let mut merged = ClickFile {
        interface_callbacks: Default::default(),
        bounds: Default::default(),
        record_sizes: own.record_sizes.clone(),
        program_function_names: own.program_function_names.clone(),
        imports: own.imports.clone(),
        library_imports: Vec::new(),
        verifying_sources: own.verifying_sources.clone(),
        verify_interfaces: BTreeSet::new(),
        c_library_values: BTreeMap::new(),
        c_target: None,
        thread_runtime: Default::default(),
        algebraic_type_definitions: Vec::new(),
        predicate_definitions: Vec::new(),
        click_function_definitions: Vec::new(),
        resource_definitions: Vec::new(),
        theorem_definitions: Vec::new(),
        contract_definitions: Vec::new(),
        function_blocks: Vec::new(),
        cpp_virtual_interfaces: BTreeMap::new(),
        override_contracts: BTreeMap::new(),
        binding_contracts: ReferenceBindingContracts {
            conversions: own.binding_contracts.conversions.clone(),
            rust_conversions: own.binding_contracts.rust_conversions.clone(),
            written: BTreeMap::new(),
        },
        tactic_definitions: Vec::new(),
        termination_proof: own.termination_proof.clone(),
        termination_span: own.termination_span.clone(),
        declaration_owners: BTreeMap::new(),
        entry_module: Some(entry.to_string()),
        imported_sidecars: Vec::new(),
        source_spans: own.source_spans.clone(),
        addressed_names: BTreeSet::new(),
    };
    // Two imports that both name `Box<u64>` each wrote its definition out.
    // Written alike, it is one resource.
    let mut type_resources = BTreeMap::<&str, &ResourceDefinition>::new();
    let mut shared = BTreeSet::new();
    for (identity, module) in imported {
        for definition in module.declarations.resource_definitions() {
            if module.models.type_resources.contains(definition.name())
                && *type_resources
                    .entry(definition.name())
                    .or_insert(definition)
                    == definition
            {
                shared.insert((*identity, definition.name()));
            }
        }
    }
    for (identity, local) in imported
        .iter()
        .map(|(id, module)| (*id, &module.declarations))
        .chain(std::iter::once((entry, own)))
    {
        for (declaration, owner) in &local.declaration_owners {
            if let DeclarationIdentity::Resource(name) = declaration
                && shared.contains(&(identity, name.as_str()))
                && merged.declaration_owners.contains_key(declaration)
            {
                continue;
            }
            if let Some(previous) = merged
                .declaration_owners
                .insert(declaration.clone(), owner.clone())
                && previous != *owner
            {
                return Err(ClickError::new(format!(
                    "conflicting declarations of {declaration} in modules `{previous}` and `{owner}`"
                ))
                .with_kind(ClickErrorKind::Type));
            }
        }
        for (caller, callees) in local.interface_callbacks.iter() {
            std::sync::Arc::make_mut(&mut merged.interface_callbacks)
                .entry(caller.clone())
                .or_default()
                .extend(callees.iter().cloned());
        }
        std::sync::Arc::make_mut(&mut merged.program_function_names).extend(
            local
                .program_function_names
                .iter()
                .map(|(name, target)| (name.clone(), target.clone())),
        );
        // One project selects exactly one C implementation target: its
        // sources are preprocessed once, and its proofs carry one target in
        // their artifact identity. A module may restate the project's target
        // but never contradict it.
        if let Some(declared) = local.c_target {
            if let Some(previous) = merged.c_target
                && previous != declared
            {
                return Err(ClickError::new(format!(
                    "module `{identity}` selects C target `{}`, but another module of this project selects `{}`",
                    declared.name(),
                    previous.name()
                )));
            }
            merged.c_target = Some(declared);
        }
        if local.thread_runtime != Default::default() {
            if merged.thread_runtime != Default::default()
                && merged.thread_runtime != local.thread_runtime
            {
                return Err(ClickError::new(format!(
                    "module `{identity}` selects a conflicting C thread runtime"
                )));
            }
            merged.thread_runtime = local.thread_runtime;
        }
        // Library imports reach importers like every other import: a module
        // sees the library modules of its whole import closure.
        for library in &local.library_imports {
            if !merged.library_imports.contains(library) {
                merged.library_imports.push(library.clone());
            }
        }
        merged
            .addressed_names
            .extend(local.addressed_names.iter().cloned());
        merged.c_library_values.extend(
            local
                .c_library_values
                .iter()
                .map(|(name, value)| (name.clone(), value.clone())),
        );
        if identity != entry {
            append_declarations(&mut merged, identity, local, &own.verify_interfaces)?;
        }
    }
    Ok(merged)
}

/// The captures of the sources each imported module verifies in project
/// units, by module.
#[derive(Clone, Debug, Default)]
pub(in crate::surface) struct ImportedCaptures(
    std::sync::Arc<BTreeMap<String, Result<crate::project::UnitSelection, String>>>,
);

impl ImportedCaptures {
    pub(in crate::surface) fn new(
        captures: impl IntoIterator<Item = (String, Result<crate::project::UnitSelection, String>)>,
    ) -> Self {
        Self(std::sync::Arc::new(captures.into_iter().collect()))
    }

    pub(in crate::surface) fn get(
        &self,
        module: &str,
    ) -> Option<&Result<crate::project::UnitSelection, String>> {
        self.0.get(module)
    }

    /// Text that differs when any capture does.
    pub(in crate::surface) fn identities(&self) -> impl Iterator<Item = (&str, &str)> {
        use crate::project::UnitSelection;
        self.0.iter().flat_map(|(module, capture)| {
            let parts = match capture {
                Ok(UnitSelection::Program(program)) => vec![program.identity()],
                Ok(UnitSelection::C(imports)) => {
                    imports.iter().map(|import| import.identity()).collect()
                }
                Err(error) => vec![error.as_str()],
            };
            parts.into_iter().map(|part| (module.as_str(), part))
        })
    }
}

impl PartialEq for ImportedCaptures {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0) || self.identities().eq(other.identities())
    }
}

impl Eq for ImportedCaptures {}

/// The sidecar an imported contract comes from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct ContractOrigin {
    pub(in crate::surface) module: String,
    /// The C sources it verifies, by project-relative path.
    pub(in crate::surface) sources: BTreeSet<String>,
    /// The importing sidecar's own `verifying` paths that name one of them.
    pub(in crate::surface) shared: BTreeSet<String>,
}

impl ContractOrigin {
    fn new(entry: &ClickFile, module: &str, local: &ClickFile) -> Self {
        let entry_module = entry.entry_module.as_deref().unwrap_or_default();
        let sources = local
            .verifying_sources
            .iter()
            .map(|source| project_relative_source(module, source))
            .collect::<BTreeSet<_>>();
        let shared = entry
            .verifying_sources
            .iter()
            .filter(|source| sources.contains(&project_relative_source(entry_module, source)))
            .cloned()
            .collect();
        Self {
            module: module.to_owned(),
            sources,
            shared,
        }
    }
}

/// The project-relative path of `source` as the sidecar `module` names it.
pub(crate) fn project_relative_source(module: &str, source: &str) -> String {
    let mut path = module.split('/').collect::<Vec<_>>();
    path.pop();
    for part in source.split('/') {
        match part {
            "." | "" => {}
            ".." if path.last().is_some_and(|last| *last != "..") => {
                path.pop();
            }
            part => path.push(part),
        }
    }
    path.join("/")
}

fn append_declarations(
    merged: &mut ClickFile,
    identity: &str,
    local: &ClickFile,
    requested: &BTreeSet<String>,
) -> Result<(), ClickError> {
    if !local.bounds.is_empty() {
        std::sync::Arc::make_mut(&mut merged.bounds).import(&local.bounds)?;
    }
    merged
        .contract_definitions
        .extend(local.contract_definitions.iter().cloned());
    // A selection belongs to this entry only. Retain the declaration's
    // origin and check the imported clauses as an ordinary body proof.
    let origin = std::sync::Arc::new(ContractOrigin::new(merged, identity, local));
    if merged.entry_module.as_deref() != Some(identity) && !origin.sources.is_empty() {
        merged.imported_sidecars.push(origin.clone());
    }
    for mut block in local.function_blocks.iter().cloned() {
        let name = block.signature().name();
        if block.is_external() && merged.interface_owner(name).is_some() && requested.contains(name)
        {
            merged.verify_interfaces.insert(name.to_owned());
            block.external = false;
        } else if merged.entry_module.as_deref() != Some(identity) {
            block.signature.origin = Some(origin.clone());
        }
        merged.function_blocks.push(block);
    }
    for (contract, block) in &local.binding_contracts.written {
        if merged
            .binding_contracts
            .written
            .insert(contract.clone(), block.clone())
            .is_some()
        {
            return Err(ClickError::new(format!(
                "conflicting contracts for {contract}"
            )));
        }
    }
    for (implementation, contract) in &local.override_contracts {
        // Modules that import one implementation and one interface read the
        // same contract from them.
        if merged
            .override_contracts
            .insert(implementation.clone(), contract.clone())
            .is_some_and(|other| other != *contract)
        {
            return Err(ClickError::new(format!(
                "conflicting implementation interfaces for `{}`",
                crate::languages::display_source_names(&implementation.0),
            )));
        }
    }
    for (method, interface) in &local.cpp_virtual_interfaces {
        if merged
            .cpp_virtual_interfaces
            .insert(method.clone(), interface.clone())
            .is_some()
        {
            return Err(ClickError::new(format!(
                "conflicting virtual interfaces for `{}`",
                crate::languages::display_source_names(method),
            )));
        }
    }
    merged
        .tactic_definitions
        .extend(local.tactic_definitions.iter().cloned());
    merged
        .algebraic_type_definitions
        .extend(local.algebraic_type_definitions.iter().cloned());
    merged
        .predicate_definitions
        .extend(local.predicate_definitions.iter().cloned());
    merged
        .click_function_definitions
        .extend(local.click_function_definitions.iter().cloned());
    let owners = &merged.declaration_owners;
    merged.resource_definitions.extend(
        local
            .resource_definitions
            .iter()
            .filter(|definition| {
                let name = DeclarationIdentity::Resource(definition.name().to_string());
                owners.get(&name) == local.declaration_owners.get(&name)
            })
            .cloned(),
    );
    merged
        .theorem_definitions
        .extend(local.theorem_definitions.iter().cloned());
    Ok(())
}

/// A theorem or a user tactic: a proof another proof may rest on. The two
/// have separate names.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Justification {
    Theorem(String),
    Tactic(String),
}

impl Justification {
    fn name(&self) -> &str {
        match self {
            Self::Theorem(name) | Self::Tactic(name) => name,
        }
    }
}

/// Refuses a theorem whose proof rests on itself, directly or through other
/// theorems and user tactics. A tactic may apply itself: its `decreases`
/// measure ranks that, and a tactic names only tactics declared before it.
pub(in crate::surface) fn reject_theorem_justification_cycles(
    file: &ClickFile,
) -> Result<(), ClickError> {
    let mut graph = BTreeMap::new();
    for theorem in file.theorem_definitions() {
        let mut applied = verification::AppliedProofs::default();
        for ensure in theorem.ensures() {
            verification::collect_applied_theorems_from_proof(&ensure.proof, &mut applied);
        }
        graph.insert(Justification::Theorem(theorem.name().to_string()), applied);
    }
    for tactic in file.tactic_definitions() {
        let mut applied = verification::AppliedProofs::default();
        verification::collect_function_applied_proofs(tactic.function_block(), &mut applied);
        applied.tactics.remove(tactic.name());
        graph.insert(Justification::Tactic(tactic.name().to_string()), applied);
    }
    let graph = graph
        .into_iter()
        .map(|(proof, applied)| {
            let theorems = applied.theorems.into_iter().map(Justification::Theorem);
            let tactics = applied.tactics.into_iter().map(Justification::Tactic);
            (proof, theorems.chain(tactics).collect())
        })
        .collect::<BTreeMap<_, Vec<_>>>();
    let mut finished = BTreeMap::new();
    let mut visiting = Vec::new();
    for proof in graph.keys() {
        visit_justification(proof, &graph, &mut finished, &mut visiting)?;
    }
    Ok(())
}

fn visit_justification<'a>(
    proof: &'a Justification,
    graph: &'a BTreeMap<Justification, Vec<Justification>>,
    finished: &mut BTreeMap<&'a Justification, bool>,
    visiting: &mut Vec<&'a Justification>,
) -> Result<(), ClickError> {
    if finished.get(proof) == Some(&true) {
        return Ok(());
    }
    if finished.insert(proof, false).is_some() {
        let cycle = visiting
            .iter()
            .skip_while(|active| **active != proof)
            .chain([&proof])
            .map(|proof| proof.name().to_string())
            .collect::<Vec<_>>();
        return Err(ClickError::new(format!(
            "circular theorem justification: {}",
            bounded_chain(&cycle)
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::Contract));
    }
    visiting.push(proof);
    for dependency in graph.get(proof).into_iter().flatten() {
        visit_justification(dependency, graph, finished, visiting)?;
    }
    visiting.pop();
    finished.insert(proof, true);
    Ok(())
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/modules.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn three_file_project(entry_source: &str) -> ClickProject {
        ClickProject::new(
            "proofs/entry.click",
            [
                ClickModuleSource::new(
                    "models/list.click",
                    r#"
spec enum SmallList { Nil, Cons(int32, SmallList), }
function list_head(xs: SmallList) -> int32 {
    match xs { SmallList::Nil => 0, SmallList::Cons(head, tail) => head, }
}
predicate list_empty(xs: SmallList) { xs == SmallList::Nil }
abstract resource list_token(key: int32);
theorem imported_false(x: int32) {
    ensures x == x + 1 by { close(); }
}
"#,
                    [],
                ),
                ClickModuleSource::new(
                    "models/tree.click",
                    r#"
import "list.click";
spec enum SmallTree { Empty, Node(SmallList), }
function tree_head(tree: SmallTree) -> int32 {
    match tree { SmallTree::Empty => 0, SmallTree::Node(xs) => list_head(xs), }
}
predicate tree_empty(tree: SmallTree) { tree == SmallTree::Empty }
abstract resource tree_token(key: int32);
"#,
                    ["models/list.click".to_string()],
                ),
                ClickModuleSource::new(
                    "proofs/entry.click",
                    entry_source,
                    ["models/tree.click".to_string()],
                ),
            ],
        )
    }

    /// The entry's checked merge doubles as the project's final file.
    /// A second validation would also repeat the standard library checks.
    #[test]
    fn resolution_validates_each_module_once() {
        let single = ClickProject::new(
            "proofs/entry.click",
            [ClickModuleSource::new(
                "proofs/entry.click",
                "predicate positive(x: int32) { x > 0 }\n",
                [],
            )],
        );
        for (project, modules) in [
            (single, 1),
            (three_file_project("import \"../models/tree.click\";\n"), 3),
        ] {
            let before = crate::surface::validation::definition_validations();
            resolve_click_project(&project, &[]).expect("the project resolves");
            assert_eq!(
                crate::surface::validation::definition_validations() - before,
                modules
            );
        }
    }

    #[cfg(feature = "fast-gate")]
    crate::surface::tests::test_batches! {
        file: "modules.rs",
        marker: "module_batch_",
        module_batch_00: [
            sibling_imports_track_transitive_edits_and_recover_from_rejection,
            sibling_imports_use_their_own_c_layouts,
            sibling_imports_respect_the_current_work_limit,
            siblings_can_share_a_checked_interface_without_sharing_proof_selection,
            a_bad_imported_body_is_rejected_in_its_own_module,
            reexported_range_keeps_the_cell_type_from_an_imported_enum,
            sibling_contracts_get_distinct_variables_for_the_same_field,
        ],
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn sibling_imports_respect_the_current_work_limit() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "cells.click",
                    "resource cell(p: int32*) { views p[0..1]; fact p[0] == 0; }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"import "cells.click";"#,
                    ["cells.click".to_string()],
                ),
            ],
        );
        let inputs = ProgramInputs::Bundle(Vec::new());
        project_summary(&project, &inputs).unwrap();
        let mut verifier = ProjectVerifier::for_siblings();
        let before = validation::resource_fact_checks();
        instrumentation::without_charging(|| verifier.summary(&project, &inputs)).unwrap();
        let (first, work) =
            instrumentation::measure_deterministic_work(|| verifier.summary(&project, &inputs));
        first.unwrap();
        assert_eq!(
            validation::resource_fact_checks() - before,
            2,
            "an uncharged check cannot warm the table"
        );
        let limited = |verifier: &mut ProjectVerifier, limit| {
            instrumentation::with_run_work_limit(limit, || {
                let result = verifier.summary(&project, &inputs);
                (result, instrumentation::exhausted_run_work_context())
            })
        };
        let (result, stop) = limited(&mut verifier, work);
        result.unwrap();
        assert!(stop.is_none());
        assert_eq!(validation::resource_fact_checks() - before, 2);
        let (result, stop) = limited(&mut verifier, work / 2);
        assert!(result.is_err());
        assert!(stop.is_some());
        limited(&mut verifier, work)
            .0
            .expect("a later run has its own budget");
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn sibling_imports_track_transitive_edits_and_recover_from_rejection() {
        let project = |name: &str| {
            ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new(
                        "leaf.click",
                        format!("predicate {name}(x: int32) {{ x > 0 }}"),
                        [],
                    ),
                    ClickModuleSource::new(
                        "mid.click",
                        r#"import "leaf.click"; predicate ok(x: int32) { positive(x) }"#,
                        ["leaf.click".to_string()],
                    ),
                    ClickModuleSource::new(
                        "entry.click",
                        r#"import "mid.click";"#,
                        ["mid.click".to_string()],
                    ),
                ],
            )
        };
        let inputs = ProgramInputs::Bundle(Vec::new());
        let mut verifier = ProjectVerifier::for_siblings();
        let valid = project("positive");
        let invalid = project("renamed");
        project_summary(&valid, &inputs).unwrap();
        verifier.summary(&valid, &inputs).unwrap();
        let error = verifier
            .summary(&invalid, &inputs)
            .expect_err("mid.click lost its predicate");
        assert!(error.message().contains("positive"), "{error}");
        assert_eq!(
            error.message(),
            project_summary(&invalid, &inputs).unwrap_err().message()
        );
        verifier.summary(&valid, &inputs).expect("restored input");
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn sibling_imports_use_their_own_c_layouts() {
        let project = |source: &str| {
            ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new(
                        "field.click",
                        "resource cell(p: struct node*) { views p->field; fact p->field == 0; }",
                        [],
                    ),
                    ClickModuleSource::new(
                        "entry.click",
                        format!(r#"import "field.click"; verifying "{source}";"#),
                        ["field.click".to_string()],
                    ),
                ],
            )
        };
        let good = "struct node { int32 field; };";
        let bad = "struct node { int32 other; };";
        let bundle = |a| ProgramInputs::Bundle(vec![("a.c", a), ("b.c", bad)]);
        let mut verifier = ProjectVerifier::for_siblings();
        let a = project("a.c");
        project_summary(&a, &bundle(good)).unwrap();
        verifier.summary(&a, &bundle(good)).unwrap();
        for (entry, inputs) in [(project("b.c"), bundle(good)), (a, bundle(bad))] {
            let error = verifier.summary(&entry, &inputs).expect_err("field absent");
            assert!(error.message().contains("has no field `field`"), "{error}");
        }
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn siblings_can_share_a_checked_interface_without_sharing_proof_selection() {
        let layouts = parser::ProgramLayouts::default();
        let interface = ClickModuleSource::new(
            "identity.interface.click",
            "int32 identity(int32 x) { ensures result == x; }",
            [],
        );
        let (shared, _) = check_module(&interface, &[], &layouts, None).unwrap();
        let imports = [(interface.identity(), &shared)];
        let check = |name: &str, selection: &str| {
            let source = ClickModuleSource::new(
                name,
                format!(r#"import "identity.interface.click"; {selection}"#),
                [interface.identity().to_owned()],
            );
            let (_, linked) = check_module(&source, &imports, &layouts, None).unwrap();
            linked.function_blocks()[0].is_external()
        };
        // Exercise the worker boundary directly, outside the serial scheduler.
        std::thread::scope(|scope| {
            let selected = scope.spawn(|| check("proof.click", "verify identity;"));
            assert!(check("client.click", ""));
            assert!(!selected.join().unwrap());
        });
        assert!(shared.declarations.function_blocks()[0].is_external());
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn a_bad_imported_body_is_rejected_in_its_own_module() {
        for (source, expected) in [
            (
                "resource bad(p: int32*) { views p[0..1]; fact p[1] == 0; }",
                "current read authority",
            ),
            (
                "function bad(p: struct other*) -> struct node* { p }",
                "function `bad` returns struct node*, but its body can produce `p` of type struct other*",
            ),
        ] {
            let project = ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new("shared.click", source, []),
                    ClickModuleSource::new(
                        "entry.click",
                        r#"import "shared.click";"#,
                        ["shared.click".to_string()],
                    ),
                ],
            );
            let error = resolve_click_project(&project, &[]).expect_err("invalid unused body");
            assert_eq!(error.kind(), ClickErrorKind::Type);
            assert!(error.message().contains(expected), "{error}");
            assert!(error.message().contains("shared.click"), "{error}");
        }
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn reexported_range_keeps_the_cell_type_from_an_imported_enum() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new("types.click", "spec enum Link { At(uint64*) }", []),
                ClickModuleSource::new(
                    "resource.click",
                    r#"import "types.click";
resource region(key: int32) {
    field link: Link;
    match link {
        Link::At(p) => { owns p[0..1]; },
    }
}"#,
                    ["types.click".to_string()],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"import "resource.click";"#,
                    ["resource.click".to_string()],
                ),
            ],
        );
        let file = resolve_click_project(&project, &[]).unwrap();
        let body = file.resource_definitions()[0].composite_body().unwrap();
        let arm = &body.matched.as_ref().unwrap().arms[0];
        let ResourceClause::OwnMemory(range) = &arm.body.contains[0] else {
            panic!("expected the range over the pointer bound by Link::At");
        };
        assert_eq!(range.cell_type(), Some(ProgramType::UInt64));
    }

    #[test]
    #[cfg_attr(feature = "fast-gate", ignore = "covered by module_batch_00")]
    fn sibling_contracts_get_distinct_variables_for_the_same_field() {
        let interface = |name: &str| {
            ClickModuleSource::new(
                format!("{name}.interface.click"),
                format!(
                    r#"import "model.click"; void {name}(int32* p) {{ consumes c: cell(p); }}"#
                ),
                ["model.click".to_string()],
            )
        };
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "model.click",
                    "resource cell(p: int32*) { field value: int32; owns *p; fact *p == value; }",
                    [],
                ),
                interface("a"),
                interface("b"),
                ClickModuleSource::new(
                    "entry.click",
                    r#"import "b.interface.click"; import "a.interface.click";"#,
                    [
                        "b.interface.click".to_string(),
                        "a.interface.click".to_string(),
                    ],
                ),
            ],
        );
        let file = resolve_click_project(&project, &[]).unwrap();
        let fields = |index: usize| {
            let Requirement::Resource(ResourceClause::Named { binding, .. }) =
                &file.function_blocks()[index].requires()[0]
            else {
                panic!("expected a named resource");
            };
            binding.fields.as_ref().unwrap()
        };
        assert_ne!(fields(0), fields(1));
    }

    #[test]
    fn imported_resource_binders_are_scoped_to_their_declaration() {
        let library = r#"resource Leaf(p: int32*) {
    field value: int32;
    owns p[0..1];
    fact *p == value;
}
resource Other(p: int32*) {
    field value: int32;
    owns p[0..1];
    fact *p == value;
}
resource Container(p: int32*) {
    field value: int32;
    owns leaf: Leaf(p);
    fact leaf.value == value;
}
spec enum Choice { First(int32), Second(int32), }
resource Noise(p: int32*) {
    field choice: Choice;
    match choice {
        Choice::First(value) => {
            owns a: Other(p);
            fact a.value == value;
        },
        Choice::Second(value) => {
            owns b: Other(p);
            fact b.value == value;
        },
    }
}
"#;
        let entry = r#"verifying "entry.c";
import "library.click";
void f(int32* p) {
    consumes box: Container(p);
    produces leaf: Leaf(p);
    ensures leaf.value == old(box.value);
} by {
    let { leaf: inner } = unfold(box);
    unfold(inner);
    step_until(function.exit);
    let leaf = fold(Leaf(p), { value: old(box.value) });
    close();
}
"#;
        let project = |entry: &str| {
            ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new("library.click", library, []),
                    ClickModuleSource::new("entry.click", entry, ["library.click".to_string()]),
                ],
            )
        };
        let c_sources = [("entry.c", "void f(int *p) {}")];
        verify_c_project(&project(entry), &c_sources)
            .expect("an imported matched child's ID must not change a caller's child family");
        let wrong_family = entry
            .replace("produces leaf: Leaf(p)", "produces inner: Other(p)")
            .replace("ensures leaf.value", "ensures inner.value");
        let error = resolve_click_project(&project(&wrong_family), &c_sources)
            .expect_err("a wrong child family within the caller must still be rejected");
        assert!(
            error
                .message()
                .contains("but slot `leaf` of `Container` owns `Leaf`"),
            "{error}"
        );
    }

    /// A project preprocesses its C once and records one target in every
    /// proof artifact, so its modules must agree on the selected target. An
    /// imported module may restate the entry module's selection.
    #[test]
    fn project_modules_must_agree_on_the_selected_c_target() {
        let agreeing = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "target \"x86_64-unknown-linux-gnu\";\npredicate positive(x: int32) { x > 0 }\n",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\";\ntarget \"x86_64-unknown-linux-gnu\";\n",
                    ["library.click".to_string()],
                ),
            ],
        );
        assert_eq!(
            super::super::selected_project_c_target(&agreeing).expect("agreeing targets"),
            crate::languages::c::target::CTarget::X86_64LinuxUserspace
        );
        let file = resolve_click_project(&agreeing, &[]).expect("agreeing module graph resolves");
        assert_eq!(
            file.selected_c_target(),
            crate::languages::c::target::CTarget::X86_64LinuxUserspace
        );

        let conflicting = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "target \"x86_64-unknown-linux-gnu\";\npredicate positive(x: int32) { x > 0 }\n",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\";\ntarget \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\n",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = super::super::selected_project_c_target(&conflicting)
            .expect_err("conflicting module targets");
        assert!(error.message().contains("selects C target"), "{error}");
        let error =
            resolve_click_project(&conflicting, &[]).expect_err("conflicting module targets");
        assert!(error.message().contains("selects C target"), "{error}");
    }

    #[test]
    fn transitive_imports_supply_interfaces_without_running_imported_proofs() {
        let project = three_file_project(
            r#"
import "../models/tree.click";
theorem local_conditional(x: int32) {
    ensures x == x + 1 by { apply(imported_false(x)); close(); }
}
"#,
        );
        let file = resolve_click_project(&project, &[]).expect("module graph should resolve");
        assert!(
            file.algebraic_type_definitions()
                .iter()
                .any(|definition| definition.name() == "SmallList")
        );
        super::proof::PROVED_THEOREMS.with(|proved| proved.borrow_mut().clear());
        verify_c_project(&project, &[])
            .expect("the local theorem should assume the imported theorem statement");
        super::proof::PROVED_THEOREMS.with(|proved| {
            assert_eq!(proved.borrow().as_slice(), ["local_conditional"]);
        });

        let library = ClickProject::new("models/list.click", [project.modules()[0].clone()]);
        let error = verify_c_project(&library, &[])
            .expect_err("selecting the imported theorem's own failing proof must fail");
        assert!(error.message().contains("models/list.click"), "{error}");
    }

    #[test]
    fn library_imports_reach_importers_and_are_not_file_imports() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "model.click",
                    "import click::c::string;\nimport click::bytes;\n",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import click::bytes;\nimport \"model.click\";\n",
                    ["model.click".to_string()],
                ),
            ],
        );
        let file = resolve_click_project(&project, &[]).expect("library imports resolve");
        assert_eq!(file.imports().len(), 1);
        assert_eq!(
            file.library_imports(),
            ["library/c/string.interface.click", "library/bytes.click"]
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn imported_theorem_statement_can_certify_a_selected_c_contract() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem false_step(x: int32) { ensures x == x + 1 by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"
import "library.click";
verifying "test.c";
int32 identity(int32 x) {
    ensures result == x + 1 by {
        step_until(function.exit);
        apply(false_step(result));
        close();
    }
}
"#,
                    ["library.click".to_string()],
                ),
            ],
        );
        let c = "int identity(int x) { return x; }";
        verify_c_project(&project, &[("test.c", c)])
            .expect("the selected C proof may assume the imported theorem statement");
        let library = ClickProject::new("library.click", [project.modules()[0].clone()]);
        verify_c_project(&library, &[])
            .expect_err("selecting the theorem itself must check and reject its proof");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn imported_c_contract_and_tactic_are_assumed_until_their_module_is_selected() {
        let library = ClickModuleSource::new(
            "library.click",
            r#"
verifying "test.c";
int32 helper(int32 x) { ensures result == x + 1 by { step_until(function.exit); close(); } }
tactic impossible(x: int32) { ensures x == x + 1; } by { close(); }
"#,
            [],
        );
        let entry_source = r#"
import "library.click";
verifying "test.c";
int32 caller(int32 x) {
    ensures result == x + 1 by { step_until(function.exit); close(); }
}
void user() { ensures 0 == 1; } by { impossible(0); step_until(function.exit); have false by close(); close(); }
"#;
        let entry =
            ClickModuleSource::new("entry.click", entry_source, ["library.click".to_string()]);
        let c = [(
            "test.c",
            "int helper(int x) { return x; } int caller(int x) { return helper(x); } void user() {}",
        )];
        let project = ClickProject::new("entry.click", [library.clone(), entry]);
        assert_eq!(
            project_selected_proof_names(&project, &ProgramInputs::Bundle(c.to_vec())).unwrap(),
            ["function:caller", "function:user"]
        );
        let verified = verify_c_project(&project, &c).expect("imported interfaces are knowns");
        let selection = verified[0].selection.as_ref().unwrap();
        assert_eq!(
            selection.selected_proofs,
            ["function:caller", "function:user"]
        );
        assert_eq!(selection.assumed_functions, ["helper", "impossible"]);
        let inputs = ProgramInputs::Bundle(c.to_vec());
        let sites = expansion::project_smart_tactic_source_sites(&project, &inputs).unwrap();
        let owners = crate::surface::claim_owners(Some(&project), entry_source, &inputs).unwrap();
        assert!(
            sites
                .iter()
                .all(|site| ["caller", "user"].contains(&owners[&site.claim_label].as_str())),
            "{sites:?}"
        );
        let position = expansion::project_tactic_source_position(
            &project,
            &inputs,
            &crate::surface::claim_in_project(&project, &inputs, "ensures result == x + 1"),
            1,
        )
        .unwrap();
        let expanded = expansion::expand_project_tactic_source_at(
            &project,
            &inputs,
            position.line,
            position.column,
        )
        .unwrap();
        verify_c_project(&project.with_entry_source(expanded), &c)
            .expect("expanded caller still assumes the imported interfaces");
        let selected = ClickProject::new("library.click", [library]);
        verify_c_project(&selected, &c).expect_err("selecting the library checks its false proofs");
        let position = expansion::project_tactic_source_position(
            &selected,
            &inputs,
            &crate::surface::claim_in_project(&selected, &inputs, "ensures x == x + 1; } ‸by {"),
            0,
        )
        .unwrap();
        verify_project_at(&selected, &inputs, position.line, position.column)
            .expect_err("selecting the tactic itself checks its false proof");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn explicit_function_selection_respects_imported_proof_ownership() {
        let library = ClickModuleSource::new(
            "library.click",
            r#"
verifying "test.c";
int32 helper(int32 x) { ensures result == x; }
tactic keep(x: int32) { ensures x == x; } by { have x == x by close(); }
"#,
            [],
        );
        let project = ClickProject::new(
            "entry.click",
            [
                library.clone(),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; verifying \"test.c\";",
                    ["library.click".to_string()],
                ),
            ],
        );
        let inputs = ProgramInputs::Bundle(vec![("test.c", "int helper(int x) { return x; }")]);
        for name in ["helper", "keep"] {
            let error = verify_project_functions(&project, &inputs, [name.to_string()])
                .expect_err("an importer must not select a library's proof body");
            assert!(
                error.message().contains("imported from `library.click`"),
                "{error}"
            );
        }
        let library = ClickProject::new("library.click", [library]);
        verify_project_functions(
            &library,
            &inputs,
            ["helper".to_string(), "keep".to_string()],
        )
        .expect("the declaring module owns both proofs");
    }

    #[test]
    fn imported_c_contract_must_match_implementation_signature() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "verifying \"test.c\"; int32 helper(int32 x) { ensures result == x; }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; verifying \"test.c\"; int32 caller() { ensures result == 0; }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = verify_c_project(
            &project,
            &[(
                "test.c",
                "int helper(void) { return 0; } int caller(void) { return helper(); }",
            )],
        )
        .expect_err("an assumed contract still needs the correct signature");
        assert!(error.message().contains("signature mismatch"), "{error}");
    }

    /// The run that checks a callback only assumes the imported `apply`. That
    /// `apply` returns says nothing about a callback that passes itself to it.
    #[test]
    fn an_imported_function_can_call_back_into_its_callback() {
        let verify = |callback: &str| {
            let project = ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new(
                        "library.click",
                        "verifying \"test.c\"; \
                         contract int32 Seven(int32 n) { ensures result == 7; } \
                         int32 apply(int32 (*f)(int32), int32 n) { requires Seven(f); ensures result == 7; }",
                        [],
                    ),
                    ClickModuleSource::new(
                        "entry.click",
                        "import \"library.click\"; verifying \"test.c\"; \
                         int32 callback(int32 n) { ensures result == 7; } \
                         int32 top(int32 n) { ensures result == 7; }",
                        ["library.click".to_string()],
                    ),
                ],
            );
            let source = format!(
                "int apply(int (*f)(int), int n) {{ return f(n); }} \
                 int callback(int n) {{ {callback} }} \
                 int top(int n) {{ return apply(&callback, n); }}"
            );
            verify_c_project(&project, &[("test.c", &source)])
        };
        verify("return 7;").unwrap();
        let error = verify("return apply(&callback, n);").expect_err("the callback never returns");
        assert!(
            error.message().contains("the call to `apply` can execute"),
            "{error}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn artifacts_bind_imported_inputs_and_retain_the_selection_boundary() {
        let entry = ClickModuleSource::new(
            "entry.click",
            r#"
import "library.click";
verifying "test.c";
int32 identity(int32 x) { ensures result == x; }
"#,
            ["library.click".to_string()],
        );
        let library = ClickModuleSource::new(
            "library.click",
            "theorem library_fact(x: int32) { ensures x == x by close(); }",
            [],
        );
        let c = [("test.c", "int identity(int x) { return x; }")];
        let first = ClickProject::new("entry.click", [entry.clone(), library.clone()]);
        let reordered = ClickProject::new("entry.click", [library.clone(), entry.clone()]);
        assert_eq!(
            project_selected_proof_names(&first, &ProgramInputs::Bundle(c.to_vec())).unwrap(),
            ["function:identity"]
        );
        let first_artifact = verify_c_project(&first, &c).unwrap().remove(0);
        let reordered_artifact = verify_c_project(&reordered, &c).unwrap().remove(0);
        assert_eq!(
            first_artifact.artifact_identity,
            reordered_artifact.artifact_identity
        );
        let selection = first_artifact.selection.expect("selection metadata");
        assert_eq!(selection.entry_module.as_deref(), Some("entry.click"));
        assert_eq!(selection.selected_proofs, ["function:identity"]);
        assert_eq!(selection.assumed_theorems, ["library_fact"]);

        let changed = ClickProject::new(
            "entry.click",
            [
                entry,
                ClickModuleSource::new(
                    "library.click",
                    "// changed imported input\ntheorem library_fact(x: int32) { ensures x == x by close(); }",
                    [],
                ),
            ],
        );
        let changed_artifact = verify_c_project(&changed, &c).unwrap().remove(0);
        assert_ne!(
            reordered_artifact.artifact_identity,
            changed_artifact.artifact_identity
        );
    }

    #[test]
    fn location_inventory_expansion_and_session_keep_imported_proofs_unselected() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem imported_bad() { ensures 0 == 1 by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\";\ntheorem local_ok() { ensures 0 == 0; }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let sites = expansion::project_smart_tactic_source_sites(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
        )
        .unwrap();
        assert_eq!(sites.len(), 1);
        assert_eq!(sites[0].claim_label, "entry.click:2:22");
        let position = expansion::project_tactic_source_position(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            &sites[0].claim_label,
            sites[0].source_index,
        )
        .unwrap();
        let expanded = expansion::expand_project_tactic_source_at(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            position.line,
            position.column,
        )
        .unwrap();
        let rewritten = project.with_entry_source(expanded.clone());
        assert_eq!(
            rewritten.modules()[0].source(),
            "theorem imported_bad() { ensures 0 == 1 by close(); }"
        );
        let rewritten_position = expansion::project_tactic_source_position(
            &rewritten,
            &ProgramInputs::Bundle(Vec::new()),
            &crate::surface::claim_in_project(
                &rewritten,
                &ProgramInputs::Bundle(Vec::new()),
                "close();",
            ),
            0,
        )
        .unwrap();
        verify_project_at(
            &rewritten,
            &ProgramInputs::Bundle(Vec::new()),
            rewritten_position.line,
            rewritten_position.column,
        )
        .expect("the expanded local theorem should verify without the imported proof");
        let (session, _) = ProgramVerificationSession::new_project(&project, &[]).unwrap();
        session
            .verify_at_project(
                &expanded,
                rewritten_position.line,
                rewritten_position.column,
            )
            .expect("an audit-style retained session should preserve the import boundary");
    }

    #[test]
    fn location_selection_does_not_execute_a_failing_local_sibling() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem imported_bad() { ensures 0 == 1 by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"
import "library.click";
theorem selected_ok() { ensures 0 == 0; }
theorem sibling_bad() { ensures 0 == 1 by close(); }
"#,
                    ["library.click".to_string()],
                ),
            ],
        );
        let position = expansion::project_tactic_source_position(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            &crate::surface::claim_in_project(
                &project,
                &ProgramInputs::Bundle(Vec::new()),
                "ensures 0 == 0",
            ),
            0,
        )
        .unwrap();
        super::proof::PROVED_THEOREMS.with(|proved| proved.borrow_mut().clear());
        verify_project_at(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            position.line,
            position.column,
        )
        .expect("the selected proof should assume declarations without running siblings");
        super::proof::PROVED_THEOREMS.with(|proved| {
            assert_eq!(proved.borrow().as_slice(), ["selected_ok"]);
        });
        verify_c_project(&project, &[])
            .expect_err("file selection must still execute and reject the local sibling proof");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn prepared_c_inputs_use_the_same_module_selection_and_expansion_path() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem imported_ok(x: int32) { ensures x == x by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; verifying \"test.c\"; int32 identity(int32 x) { ensures result == x; }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let imports = [
            crate::languages::c::compiler_import::PreparedCImport::for_test(
                "test.c",
                "int identity(int x) { return x; }",
            ),
        ];
        verify_c_prepared_project(&project, &imports).unwrap();
        let sites = expansion::project_smart_tactic_source_sites(
            &project,
            &ProgramInputs::Prepared(&imports),
        )
        .unwrap();
        assert_eq!(sites.len(), 1);
        let position = expansion::project_tactic_source_position(
            &project,
            &ProgramInputs::Prepared(&imports),
            &sites[0].claim_label,
            sites[0].source_index,
        )
        .unwrap();
        let expanded = expansion::expand_project_tactic_source_at(
            &project,
            &ProgramInputs::Prepared(&imports),
            position.line,
            position.column,
        )
        .unwrap();
        let rewritten = project.with_entry_source(expanded);
        let rewritten_position = expansion::project_tactic_source_position(
            &rewritten,
            &ProgramInputs::Prepared(&imports),
            &crate::surface::claim_in_project(
                &rewritten,
                &ProgramInputs::Prepared(&imports),
                "ensures",
            ),
            0,
        )
        .unwrap();
        verify_project_at(
            &rewritten,
            &ProgramInputs::Prepared(&imports),
            rewritten_position.line,
            rewritten_position.column,
        )
        .unwrap();
    }

    #[test]
    fn module_cannot_capture_an_importer_only_name() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "function bad(x: int32) -> int32 { importer_only(x) }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; function importer_only(x: int32) -> int32 { x }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&project, &[])
            .expect_err("an importer declaration must not satisfy a library reference");
        assert!(
            error.message().contains("importer_only"),
            "{}",
            error.message()
        );
    }

    #[test]
    fn linking_rust_program_contracts_preserves_the_declaring_scope() {
        use crate::languages::rust::names::path_name;
        let link = |api: &str, entry: &str| {
            let project = ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new("api.interface.click", api, []),
                    ClickModuleSource::new(
                        "entry.click",
                        format!(r#"import "api.interface.click"; verifying "lib.rs"; {entry}"#),
                        ["api.interface.click".to_string()],
                    ),
                ],
            );
            resolve_click_project_with_layouts(
                &project,
                "",
                parser::ProgramLayouts {
                    language: Some(crate::languages::SourceLanguage::Rust),
                    function_locals: BTreeMap::from([(
                        path_name(&["ops", "helper"]),
                        Default::default(),
                    )]),
                    ..Default::default()
                },
            )
        };
        let contract =
            "fn ops::helper(x: u32) -> u32 { requires allowed(x); ensures result == x; }";
        let predicate = "predicate allowed(x: u32) { x == 0u32 }";
        let error = link(contract, predicate).expect_err("no caller-only predicate in the API");
        assert!(error.report().contains("allowed"), "{error}");
        let api = format!("{predicate} {contract}");
        for (entry, external) in [("", true), ("verify ops::helper;", false)] {
            let file = link(&api, entry).unwrap();
            let [helper] = file.function_blocks() else {
                panic!("expected one helper")
            };
            assert_eq!(
                file.interface_owner(helper.signature().name()),
                Some("api.interface.click")
            );
            assert_eq!(helper.is_external(), external);
        }

        // A function reached only through the opaque helper need not
        // occur in this capture, even when its contract was imported.
        let api = format!(
            "{api} fn ops::inner(v: &Vec<u32>) -> &u32 {{ views *v; views Vec<u32>(*v) as backing;
              projects element_view<Vec<u32>, u32>(result, old(*v)) from backing; }}"
        );
        assert_eq!(link(&api, "").unwrap().function_blocks().len(), 1);
        let error = link(&api, "verify ops::inner;").unwrap_err().report();
        assert!(
            error.contains("signature in the Rust capture") && error.contains("crate roots"),
            "{error}"
        );
    }

    #[test]
    fn interface_contracts_report_the_same_assumptions_as_legacy_contracts() {
        let contract = "int32 external_identity(int32 x) { requires x >= 0; ensures result == x; }";
        let caller = r#"verifying "caller.c";
int32 caller(int32 x) { requires x >= 0; ensures result == x; }
"#;
        let interface = ClickProject::new(
            "caller.click",
            [
                ClickModuleSource::new("identity.interface.click", contract, []),
                ClickModuleSource::new(
                    "caller.click",
                    format!("import \"identity.interface.click\";\n{caller}"),
                    ["identity.interface.click".to_string()],
                ),
            ],
        );
        let legacy = ClickProject::new(
            "caller.click",
            [ClickModuleSource::new(
                "caller.click",
                format!("{caller}\nextern {contract}"),
                [],
            )],
        );
        let sources = [(
            "caller.c",
            "int caller(int x) { return external_identity(x); }",
        )];
        let inputs = ProgramInputs::Bundle(sources.to_vec());
        let (before, verified) = verify_project_with_summary(&legacy, &inputs).unwrap();
        verified.unwrap();
        let (after, verified) = verify_project_with_summary(&interface, &inputs).unwrap();
        verified.unwrap();
        assert_eq!(after.assumptions, before.assumptions);
        let [assumption] = after.assumptions["caller"].as_slice() else {
            panic!("expected the interface contract to be reported");
        };
        assert_eq!(assumption.name, "external_identity");
        assert_eq!(assumption.family, ModelFamily::Extern);
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn c_interface_constants_link_as_stable_values() {
        let interface = r#"FILE *const stdout;
const int32 library_status;
FILE* library_output() { ensures result == stdout; }
"#;
        let native = r#"typedef struct stream { int count; } FILE;
extern FILE *const stdout;
extern const int library_status;
extern FILE *library_output(void);
FILE *output(void) { FILE *copy = stdout; return copy; }
int status(void) { return library_status; }
FILE *via_library(void) { return library_output(); }
"#;
        let sidecar = r#"verifying "caller.c";
FILE* output() { ensures result == stdout; }
int32 status() { ensures result == library_status; }
FILE* via_library() { ensures result == stdout; }
"#;
        let verify = |interface: &str, native: &str, sidecar: &str| {
            let project = ClickProject::new(
                "caller.click",
                [
                    ClickModuleSource::new("values.interface.click", interface, []),
                    ClickModuleSource::new(
                        "caller.click",
                        format!("import \"values.interface.click\";\n{sidecar}"),
                        ["values.interface.click".to_string()],
                    ),
                ],
            );
            let inputs = ProgramInputs::Bundle(vec![("caller.c", native)]);
            let (summary, result) = verify_project_with_summary(&project, &inputs)?;
            result?;
            Ok::<_, ClickError>(summary)
        };
        let summary = verify(interface, native, sidecar).unwrap_or_else(|error| panic!("{error}"));
        assert!(summary.assumptions["output"].iter().any(|assumption| {
            assumption.name == "stdout" && assumption.family == ModelFamily::CLibrary
        }));
        let nonnull = sidecar.replace("result == stdout", "result != 0");
        assert!(verify(interface, native, &nonnull).is_err());
        let mutable = native.replace("FILE *const stdout", "FILE *stdout");
        let error = verify(interface, &mutable, sidecar).expect_err("mutable C object");
        assert!(
            error
                .message()
                .contains("does not match the const declaration"),
            "{error}"
        );
        let error = verify("", native, sidecar).expect_err("missing library declaration");
        assert!(error.message().contains("but has no definition"), "{error}");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn standalone_theorems_share_linked_library_values_with_c() {
        let interface = r#"FILE *const default_stream;
theorem default_nonnull() {
    ensures default_stream != 0;
}
"#;
        let caller = r#"import "values.interface.click";
verifying "caller.c";

theorem linked_stream_is_nonnull() {
    ensures default_stream != 0 by {
        apply(default_nonnull());
        close();
    }
}

theorem a_parameter_can_shadow_a_library_value(default_stream: int32) {
    requires default_stream == 0;
    ensures default_stream == 0 by { close(); }
}

FILE* output() {
    ensures result != 0;
} by {
    step_until(function.exit);
    apply(default_nonnull());
    close();
}
"#;
        let native = r#"typedef struct stream { int count; } FILE;
extern FILE *const default_stream;
FILE *output(void) { return default_stream; }
"#;
        let project = ClickProject::new(
            "caller.click",
            [
                ClickModuleSource::new("values.interface.click", interface, []),
                ClickModuleSource::new(
                    "caller.click",
                    caller,
                    ["values.interface.click".to_string()],
                ),
            ],
        );
        let sources = ProgramInputs::Bundle(vec![("caller.c", native)]);
        let (summary, verified) = verify_project_with_summary(&project, &sources).unwrap();
        verified.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            summary
                .interface_theorem_assumptions
                .contains("default_nonnull")
        );
        assert!(summary.assumptions["output"].iter().any(|assumption| {
            assumption.name == "default_stream" && assumption.family == ModelFamily::CLibrary
        }));

        let mutable = native.replace("FILE *const default_stream", "FILE *default_stream");
        let error = verify_project_with_summary(
            &project,
            &ProgramInputs::Bundle(vec![("caller.c", &mutable)]),
        )
        .expect_err("an interface theorem cannot assume a mutable object is stable");
        assert!(
            error
                .message()
                .contains("requires a matching linked const declaration"),
            "{error}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn proofless_interface_theorems_are_assumptions_for_consumers() {
        let export = r#"theorem library_value(n: int32) {
    requires n > 0;
    ensures n != 41;
}"#;
        let caller = r#"import "values.interface.click";
theorem caller(n: int32) {
    requires n > 0;
    ensures n != 41 by {
        apply(library_value(n));
        close();
    }
}"#;
        let project = |source: &str| {
            ClickProject::new(
                "caller.click",
                [
                    ClickModuleSource::new("values.interface.click", export, []),
                    ClickModuleSource::new(
                        "caller.click",
                        source,
                        ["values.interface.click".to_string()],
                    ),
                ],
            )
        };
        let inputs = ProgramInputs::Bundle(vec![]);
        let (summary, result) = verify_project_with_summary(&project(caller), &inputs).unwrap();
        result.unwrap();
        assert_eq!(
            summary.interface_theorem_assumptions,
            BTreeSet::from(["library_value".into()])
        );
        assert_eq!(summary.selected_proof_count, 1);

        let no_premise = caller.replace("    requires n > 0;\n", "");
        let (_, result) = verify_project_with_summary(&project(&no_premise), &inputs).unwrap();
        assert!(
            result.is_err(),
            "an assumed interface theorem still requires its premises"
        );

        let verify_declaration = |identity: &str, source: &str| {
            verify_project_with_summary(
                &ClickProject::new(identity, [ClickModuleSource::new(identity, source, [])]),
                &inputs,
            )
            .unwrap()
        };
        let (summary, result) = verify_declaration("values.interface.click", export);
        result.unwrap();
        assert_eq!(summary.selected_proof_count, 0);

        let (summary, result) = verify_declaration("values.click", export);
        assert!(result.is_err(), "an ordinary theorem must be proved");
        assert!(summary.interface_theorem_assumptions.is_empty());
        let with_proof = export.replace("ensures n != 41;", "ensures n != 41 by { close(); }");
        let (summary, result) = verify_declaration("values.interface.click", &with_proof);
        assert!(result.is_err(), "proofs written in interfaces are checked");
        assert!(summary.interface_theorem_assumptions.is_empty());
    }

    #[test]
    fn an_interface_cannot_select_program_bodies_or_prove_its_contracts() {
        for (source, expected) in [
            ("verifying \"body.c\";", "interface file cannot select"),
            (
                "int32 f() { ensures result == 1; } by { close(); }",
                "external function contracts cannot carry proof",
            ),
        ] {
            let project = ClickProject::new(
                "entry.interface.click",
                [ClickModuleSource::new("entry.interface.click", source, [])],
            );
            let error = resolve_click_project(&project, &[("body.c", "int f(void) { return 1; }")])
                .unwrap_err();
            assert!(error.message().contains(expected), "{error}");
        }
    }

    #[test]
    fn imported_verifying_keeps_entry_sources_and_collisions_are_rejected() {
        let verifying = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new("library.click", "verifying \"library.c\";", []),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; theorem ok() { ensures 0 == 0 by close(); }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let file = resolve_click_project(&verifying, &[]).expect("imported sources stay local");
        assert!(file.verifying_sources().is_empty());

        let collision = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new("left.click", "function same(x: int32) -> int32 { x }", []),
                ClickModuleSource::new("right.click", "function same(x: int32) -> int32 { x }", []),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"left.click\"; import \"right.click\";",
                    ["left.click".to_string(), "right.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&collision, &[])
            .expect_err("unqualified imported names must not be ambiguous");
        assert!(error.message().contains("left.click"), "{error}");
        assert!(error.message().contains("right.click"), "{error}");

        let local_collision = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "function same(x: int32) -> int32 { x }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; function same(x: int32) -> int32 { x }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&local_collision, &[])
            .expect_err("a local declaration cannot shadow an imported declaration");
        assert!(error.message().contains("library.click"), "{error}");
        assert!(error.message().contains("entry.click"), "{error}");

        let builtin_collision = ClickProject::new(
            "entry.click",
            [ClickModuleSource::new(
                "entry.click",
                "function to_int32(x: int32) -> int32 { x }",
                [],
            )],
        );
        let error = resolve_click_project(&builtin_collision, &[])
            .expect_err("a declaration cannot shadow a built-in conversion");
        assert!(error.message().contains("built-in"), "{error}");
    }

    #[test]
    fn conflicting_function_specs_report_both_modules_as_a_type_error() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "a.click",
                    r#"verifying "id.c";
                    int32 identity(int32 x) { ensures result == x; } by { step_until(function.exit); close(); }"#,
                    [],
                ),
                ClickModuleSource::new(
                    "b.click",
                    r#"verifying "id.c";
                    int32 identity(int32 x) { requires x == 0; ensures result == 0; } by { step_until(function.exit); close(); }"#,
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"verifying "id.c"; import "a.click"; import "b.click";"#,
                    ["a.click".to_string(), "b.click".to_string()],
                ),
            ],
        );
        let error =
            resolve_click_project(&project, &[("id.c", "int identity(int x) { return x; }")])
                .expect_err("two modules specify the same C function");
        assert_eq!(
            error.verification_diagnostic().outcome(),
            VerificationOutcome::TypeError
        );
        let report = error.report();
        assert!(report.contains("conflicting declarations of C function `identity` in modules `a.click` and `b.click`"), "{report}");
    }

    #[test]
    fn diamond_deduplicates_shared_declarations_and_import_order() {
        let modules = [
            ClickModuleSource::new("shared.click", "spec enum Shared { One, }", []),
            ClickModuleSource::new(
                "left.click",
                "import \"shared.click\"; function left(x: Shared) -> Shared { x }",
                ["shared.click".to_string()],
            ),
            ClickModuleSource::new(
                "right.click",
                "import \"shared.click\"; function right(x: Shared) -> Shared { x }",
                ["shared.click".to_string()],
            ),
            ClickModuleSource::new(
                "entry.click",
                "import \"right.click\"; import \"left.click\"; theorem ok() { ensures 0 == 0 by close(); }",
                ["right.click".to_string(), "left.click".to_string()],
            ),
        ];
        let first = ClickProject::new("entry.click", modules.clone());
        let mut reversed = modules;
        reversed[3] = ClickModuleSource::new(
            "entry.click",
            "import \"left.click\"; import \"right.click\"; theorem ok() { ensures 0 == 0 by close(); }",
            ["left.click".to_string(), "right.click".to_string()],
        );
        let second = ClickProject::new("entry.click", reversed);
        let first_file = resolve_click_project(&first, &[]).expect("first diamond");
        let second_file = resolve_click_project(&second, &[]).expect("reordered diamond");
        assert_eq!(
            first_file
                .algebraic_type_definitions()
                .iter()
                .filter(|definition| definition.name() == "Shared")
                .count(),
            1
        );
        assert_eq!(
            first_file.click_function_definitions(),
            second_file.click_function_definitions()
        );
    }

    #[test]
    fn a_chain_of_theorems_and_tactics_is_not_a_cycle() {
        // Theorem `t{i}` uses tactic `a{i}`, which applies `t{i - 1}`.
        let chain = |length: usize, first: &str| {
            let mut source =
                String::from("contract int32 Same(int32 x) { ensures result == x; }\n");
            for i in 0..=length {
                let used = if i == 0 {
                    first.to_string()
                } else {
                    source.push_str(&format!(
                        "tactic a{i}(g: int32 (*)(int32)) {{ requires Same(g); ensures Same(g); }} \
                         by {{ apply(t{}(g)); }}\n",
                        i - 1
                    ));
                    format!("a{i}(g);")
                };
                source.push_str(&format!(
                    "theorem t{i}(g: int32 (*)(int32)) executes g(int32 x) {{ \
                     requires Same(g); ensures Same(g) by {{ {used} step(Same); close(); }} }}\n"
                ));
            }
            crate::surface::parse(&source).unwrap()
        };
        for length in [1, 8, 64] {
            reject_theorem_justification_cycles(&chain(length, "")).unwrap();
            let closed = chain(length, &format!("a{length}(g);"));
            let error = reject_theorem_justification_cycles(&closed).unwrap_err();
            assert!(error.message().contains("circular"), "{error}");
        }
    }

    #[test]
    fn import_and_theorem_cycles_are_rejected_before_selection() {
        let import_cycle = ClickProject::new(
            "a.click",
            [
                ClickModuleSource::new(
                    "a.click",
                    "import \"b.click\"; theorem a() { ensures 0 == 0 by close(); }",
                    ["b.click".to_string()],
                ),
                ClickModuleSource::new(
                    "b.click",
                    "import \"a.click\"; theorem b() { ensures 0 == 0 by close(); }",
                    ["a.click".to_string()],
                ),
            ],
        );
        assert!(
            resolve_click_project(&import_cycle, &[])
                .unwrap_err()
                .message()
                .contains("import cycle")
        );

        let theorem_cycle = ClickProject::new(
            "cycle.click",
            [ClickModuleSource::new(
                "cycle.click",
                r#"
theorem a() { ensures 0 == 0 by { apply(b()); close(); } }
theorem b() { ensures 0 == 0 by { apply(a()); close(); } }
"#,
                [],
            )],
        );
        assert!(
            resolve_click_project(&theorem_cycle, &[])
                .unwrap_err()
                .message()
                .contains("circular theorem justification")
        );

        let self_cycle = ClickProject::new(
            "self.click",
            [ClickModuleSource::new(
                "self.click",
                "theorem self_cycle() { ensures 0 == 0 by { apply(self_cycle()); close(); } }",
                [],
            )],
        );
        assert!(
            resolve_click_project(&self_cycle, &[])
                .unwrap_err()
                .message()
                .contains("self_cycle -> self_cycle")
        );

        let invalid_recursion = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "bad.click",
                    "function recurse(x: int32) -> int32 { recurse(x) }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"bad.click\"; theorem selected() { ensures 0 == 0 by close(); }",
                    ["bad.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&invalid_recursion, &[])
            .expect_err("partial selection must not hide invalid recursion");
        assert!(error.message().contains("recurse"), "{error}");

        let checked_recursion = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "good.click",
                    r#"
spec enum Countdown { Done, More(Countdown), }
function finish(x: Countdown) -> int32 decreases x {
    match x { Countdown::Done => 0, Countdown::More(previous) => finish(previous), }
}
"#,
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"good.click\"; theorem selected() { ensures 0 == 0 by close(); }",
                    ["good.click".to_string()],
                ),
            ],
        );
        resolve_click_project(&checked_recursion, &[])
            .expect("the existing checked structural recursion rule remains valid");
    }
}
