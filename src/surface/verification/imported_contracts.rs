//! Which C definitions an imported contract applies to. The sidecar that
//! declares a contract proved it for a definition in the sources it verifies.
//! Another definition of the same name can do something else.

use super::*;
use crate::languages::interface::ImportedFunction;
use crate::surface::modules::{ContractOrigin, project_relative_source};

/// The source text's address, its path, and the path it is parsed as.
pub(super) type UnitKey = (Option<usize>, String, String);

/// Refuses an imported contract, or an `extern` one this sidecar writes, that
/// would be used for a definition it was not proved for.
pub(super) fn check(
    file: &ClickFile,
    c_sources: &ProgramSourceContext<'_>,
    functions: &BTreeMap<String, (String, ImportedFunction)>,
) -> Result<(), ClickError> {
    check_declarations(file, c_sources)?;
    let mut blocks = BTreeMap::<&str, Vec<&FunctionBlock>>::new();
    for block in file.function_blocks() {
        blocks
            .entry(block.signature().name())
            .or_default()
            .push(block);
    }
    for (source, function) in functions.values() {
        // A C++ or Rust source also lists the functions it only declares.
        if matches!(c_sources.source, ProgramSource::Program { .. })
            && function.prelowered_kernel_function().is_none()
        {
            continue;
        }
        let name = function.source_name();
        let Some(block) = blocks
            .get(name)
            .into_iter()
            .flatten()
            .find(|block| block.signature().matches_c_definition(source, function))
        else {
            continue;
        };
        if block.is_external() {
            if file.interface_owner(name).is_none()
                && function.name() != name
                && standard_library_function_block(name)?.as_ref() != Some(*block)
            {
                return Err(ClickError::new(format!(
                    "external function `{name}` is also defined by the `verifying` source `{source}`"
                ))
                .with_kind(ClickErrorKind::Type));
            }
            continue;
        }
        let Some(origin) = &block.signature().origin else {
            continue;
        };
        if origin.shared.contains(source) {
            continue;
        }
        if let Err(reason) = same_definition(file, c_sources, block, origin, source, name) {
            return Err(ClickError::new(format!(
                "the contract of `{name}` imported from `{}` was not proved for the definition in `{source}`: {reason}; verify `{name}` here instead of importing its contract, or define it once in a file both sources include",
                origin.module
            ))
            .with_proof_refusal(ProofRefusal::Contract));
        }
    }
    Ok(())
}

/// Refuses an imported sidecar whose sources declare a type or object
/// differently from this sidecar's. Its theorems, definitions and contracts
/// were proved with its own declarations and are read here with these.
fn check_declarations(
    file: &ClickFile,
    c_sources: &ProgramSourceContext<'_>,
) -> Result<(), ClickError> {
    // Two project files can give their units different compiler options.
    let project = |module: &str| c_sources.unit_projects.get(module);
    let ours = project(file.entry_module().unwrap_or_default());
    if let Some(origin) = (file.imported_sidecars.iter())
        .find(|origin| !file.verifying_sources.is_empty() && project(&origin.module) != ours)
    {
        return Err(ClickError::new(format!(
            "`{}` cannot be imported here: its sources are not compiled by the same `click.project.json` as this sidecar's, so its declarations can have another meaning",
            origin.module
        ))
        .with_proof_refusal(ProofRefusal::Contract));
    }
    let ProgramSource::Bundle(bundle) = &c_sources.source else {
        return Ok(());
    };
    if file.imported_sidecars.is_empty() || file.verifying_sources.is_empty() {
        return Ok(());
    }
    let target = file.selected_c_target();
    let imported = imported_bundle(c_sources);
    for origin in &file.imported_sidecars {
        // A project unit's declarations are in its capture.
        if c_sources.unit_projects.contains_key(&origin.module) {
            continue;
        }
        let refuse = |reason: String| {
            ClickError::new(format!(
                "`{}` cannot be imported here: {reason}; what it proves holds of its own declarations",
                origin.module
            ))
            .with_proof_refusal(ProofRefusal::Contract)
        };
        for ours in &file.verifying_sources {
            let left = comparable_unit(ours, ours, bundle, c_sources, target).map_err(refuse)?;
            for theirs in &origin.sources {
                if origin.shared.contains(ours)
                    && project_relative_source(file.entry_module().unwrap_or_default(), ours)
                        == *theirs
                {
                    continue;
                }
                let right =
                    comparable_unit(theirs, ours, &imported, c_sources, target).map_err(refuse)?;
                if let Some(name) = differing_declaration(&left, &right) {
                    return Err(refuse(format!(
                        "`{theirs}` and `{ours}` declare `{name}` differently"
                    )));
                }
            }
        }
    }
    Ok(())
}

fn imported_bundle<'a>(c_sources: &'a ProgramSourceContext<'_>) -> BTreeMap<&'a str, &'a str> {
    (c_sources.imported_c_sources.iter())
        .map(|(path, source)| (path.as_str(), source.as_str()))
        .collect()
}

/// Parses `path` as the file `logical_path`, to compare its definitions.
fn comparable_unit(
    path: &str,
    logical_path: &str,
    bundle: &BTreeMap<&str, &str>,
    c_sources: &ProgramSourceContext<'_>,
    target: CTarget,
) -> Result<Arc<syntax::CTranslationUnit>, String> {
    // The importing sidecar's file and an imported one can share a path.
    let key = (
        bundle.get(path).map(|source| source.as_ptr() as usize),
        path.to_owned(),
        logical_path.to_owned(),
    );
    if let Some(unit) = c_sources.comparable_units.borrow().get(&key) {
        return Ok(Arc::clone(unit));
    }
    let expanded = crate::languages::c::source::expand_includes_for_target(path, bundle, target)
        .map_err(|error| error.to_string())?;
    let unit = syntax::parse_translation_unit_for_comparison(
        expanded.source(),
        logical_path,
        expanded.line_map(),
        target,
        &c_sources.interface_candidates,
        crate::surface::validation::variadic_types,
    )
    .map(Arc::new)
    .map_err(|error| format!("`{path}` does not parse: {error}"))?;
    (c_sources.comparable_units.borrow_mut()).insert(key, Arc::clone(&unit));
    Ok(unit)
}

/// Shows that `name` in this sidecar's `source` is the definition that
/// `origin` proved its contract for: the same body, reaching the same
/// functions, with every declaration a body or contract could name the same.
fn same_definition(
    file: &ClickFile,
    c_sources: &ProgramSourceContext<'_>,
    block: &FunctionBlock,
    origin: &ContractOrigin,
    source: &str,
    name: &str,
) -> Result<(), String> {
    let ProgramSource::Bundle(bundle) = &c_sources.source else {
        return Err(
            "Click compares the definitions of two files only for C sources without a project unit"
                .into(),
        );
    };
    let target = file.selected_c_target();
    let imported = imported_bundle(c_sources);
    let our_unit = |path: &str| comparable_unit(path, path, bundle, c_sources, target);
    // Parsed under one of our files' names, declarations local to either file
    // have the same identities, so equality decides.
    let their_unit =
        |path: &str, ours: &str| comparable_unit(path, ours, &imported, c_sources, target);

    let selected = (block.signature().c_source.as_deref())
        .map(|path| project_relative_source(&origin.module, path));
    let mut proved_in = Vec::new();
    for path in &origin.sources {
        if selected.as_ref().is_none_or(|selected| selected == path)
            && (their_unit(path, source)?.functions.iter())
                .any(|function| function.source_name() == name)
        {
            proved_in.push(path);
        }
    }
    let [proved_in] = proved_in[..] else {
        return Err(format!(
            "`{}` verifies no single definition of it",
            origin.module
        ));
    };
    let here = our_unit(source)?;
    let there = their_unit(proved_in, source)?;

    let entry = file.entry_module.as_deref().unwrap_or_default();
    for ours in &file.verifying_sources {
        let same_as = project_relative_source(entry, ours);
        for theirs in &origin.sources {
            let left = our_unit(ours)?;
            let right = their_unit(theirs, ours)?;
            // `source` has its own copy of each `static` object `proved_in`
            // has. No other file may know the object by the same name, since
            // a function there would change one copy and not the other.
            let copies = if ours == source && theirs == proved_in {
                None
            } else if same_as != *theirs {
                shared_static_object(&left, &right).map(|name| (theirs, ours.as_str(), name))
            } else if theirs == proved_in {
                shared_static_object(&here, &there).map(|name| (proved_in, source, name))
            } else {
                None
            };
            if let Some((theirs, ours, name)) = copies {
                return Err(format!(
                    "`{theirs}` and `{ours}` each have their own `static` object `{name}`"
                ));
            }
        }
    }

    // Each function reached, with the pair of files that reached it: a name
    // local to its file means that file's function.
    let mut pending = (here.functions.iter())
        .filter(|function| function.source_name() == name)
        .map(|function| function.name().to_owned())
        // A body can call a function through an object that both files
        // initialize with its address.
        .chain(
            initializer_functions(&here)
                .intersection(&initializer_functions(&there))
                .cloned(),
        )
        .map(|key| (key, source, proved_in.as_str()))
        .collect::<Vec<_>>();
    let mut reached = BTreeSet::new();
    while let Some((key, ours, theirs)) = pending.pop() {
        if !reached.insert(key.clone()) {
            continue;
        }
        let local = crate::languages::c::function_names::source_spelling(&key) != key;
        let definition = |unit: Arc<syntax::CTranslationUnit>| {
            (unit.functions.iter())
                .find(|function| function.name() == key)
                .cloned()
        };
        let mut left = None;
        for path in &file.verifying_sources {
            if left.is_none() && (!local || path == ours) {
                left = definition(our_unit(path)?).map(|function| (path.as_str(), function));
            }
        }
        let logical = left.as_ref().map_or(source, |(path, _)| path);
        let mut right = None;
        for path in &origin.sources {
            if right.is_none() && (!local || path == theirs) {
                right = definition(their_unit(path, logical)?)
                    .map(|function| (path.as_str(), function));
            }
        }
        match (left, right) {
            (Some((ours, left)), Some((theirs, right))) if left.same_c_definition(&right) => {
                pending.extend(
                    c_statement_calls(&left)
                        .into_iter()
                        .map(|key| (key, ours, theirs)),
                );
            }
            // The linker gives one external symbol one definition.
            (None, None) if !local => {}
            (Some(_), None) | (None, Some(_)) if !local && key != name => {}
            _ => {
                let key = crate::languages::c::function_names::source_spelling(&key);
                return Err(format!(
                    "Click cannot show that `{proved_in}` defines `{key}` the same way"
                ));
            }
        }
    }
    Ok(())
}

/// The functions whose address some static object of `unit` starts with.
fn initializer_functions(unit: &syntax::CTranslationUnit) -> BTreeSet<String> {
    let aggregates = (unit.global_aggregates.values())
        .filter_map(|object| object.initializer())
        .chain((unit.global_aggregate_arrays.values()).filter_map(|object| object.initializer()))
        .chain(unit.functions.iter().flat_map(|function| {
            (function
                .static_aggregates()
                .values()
                .map(|object| object.initializer()))
            .chain((function.static_aggregate_arrays().values()).map(|object| object.initializer()))
        }))
        .flatten()
        .map(|field| field.value());
    let arrays = (unit.global_arrays.values())
        .filter_map(|object| object.initializer())
        .chain(unit.functions.iter().flat_map(|function| {
            (function.static_arrays().values()).map(|object| object.initializer())
        }))
        .flat_map(|array| array.values());
    let scalars = (unit.globals.values())
        .filter_map(|object| object.initializer())
        .chain(unit.functions.iter().flat_map(|function| {
            (function.static_locals().values()).map(|object| object.initializer())
        }));
    let mut names = BTreeSet::new();
    for value in aggregates.chain(arrays).chain(scalars) {
        collect_function_addresses(value, &mut names);
    }
    names
}

/// A name both units declare with different meanings. Two declarations with
/// external linkage name one object, whose constant value must agree.
fn differing_declaration(
    left: &syntax::CTranslationUnit,
    right: &syntax::CTranslationUnit,
) -> Option<String> {
    macro_rules! differing {
        ($table:ident, $left:ident, $right:ident, $may_differ:expr) => {
            for (name, $left) in &left.$table {
                if let Some($right) = right.$table.get(name)
                    && $left != $right
                    && !$may_differ
                {
                    return Some(name.clone());
                }
            }
        };
    }
    macro_rules! differing_objects {
        ($($table:ident)*) => {$(
            differing!($table, l, r, !l.is_file_static() && !r.is_file_static() && !(
                l.is_constant() && l.is_initialized_definition()
                    && r.is_constant() && r.is_initialized_definition()
            ));
        )*};
    }
    differing!(structs, l, r, false);
    differing!(unions, l, r, false);
    differing!(head_typedefs, l, r, false);
    differing_objects!(globals global_arrays global_aggregates global_aggregate_arrays);
    None
}

/// A `static` object of both units that code can change.
fn shared_static_object(
    left: &syntax::CTranslationUnit,
    right: &syntax::CTranslationUnit,
) -> Option<String> {
    macro_rules! shared {
        ($($table:ident)*) => {
            None$(.or_else(|| {
                (left.$table.iter())
                    .filter(|(_, object)| object.is_file_static() && !object.is_constant())
                    .find(|(name, _)| right.$table.contains_key(*name))
                    .map(|(name, _)| name.clone())
            }))*
        };
    }
    shared!(globals global_arrays global_aggregates global_aggregate_arrays)
}
