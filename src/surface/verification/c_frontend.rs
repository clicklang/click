//! The C frontend: parses the verifying translation units of a source
//! bundle or of compiler-prepared C imports, links them, and builds the
//! layouts and objects a sidecar is parsed against. A prepared program of
//! another language arrives already lowered and does not pass through here.

use super::*;
use crate::languages::interface::StorageDeclaration;

#[cfg(test)]
mod variadic_tests;

/// Parses the verifying C translation units and links them: declarations
/// checked compatible, globals merged across units and file-scope `static`s
/// kept to their own unit. Each function comes with the source defining it.
pub(super) fn link_c_units(
    verifying_sources: &[String],
    target: CTarget,
    thread_runtime: crate::languages::c::thread_runtime::CThreadRuntime,
    external_functions: &[(&str, bool)],
    library_values: &BTreeMap<String, super::super::CLibraryValue>,
    c_sources: &ProgramSourceContext<'_>,
    build_storage: bool,
) -> Result<BTreeMap<String, (String, crate::languages::interface::ImportedFunction)>, ClickError> {
    let mut parsed = BTreeMap::new();
    let mut units = BTreeMap::new();
    for source_path in verifying_sources {
        let unit = parse_c_source_unit(source_path, c_sources, target)?;
        units.insert(source_path.clone(), unit);
    }

    let has_threads =
        thread_runtime == crate::languages::c::thread_runtime::CThreadRuntime::ModeledPthread;
    if has_threads {
        validate_modeled_pthread_binding(&units)?;
    }

    let link_error = |message: String| ClickError::new(message).with_kind(ClickErrorKind::Type);
    // Headers may declare libc objects that the verified program never uses.
    // Keep those declarations for compatibility checks, but require storage
    // only when a C value or address expression actually names the object.
    let referenced_external_objects = units
        .values()
        .flat_map(|unit| unit.referenced_external_objects.iter())
        .cloned()
        .collect::<BTreeSet<_>>();

    for (source_path, unit) in &units {
        // Linking installs storage on its own functions. Keep the parsed unit immutable.
        for function in &unit.functions {
            let function_name = function.name().to_string();
            let previous = parsed.insert(
                function_name.clone(),
                (source_path.clone(), function.clone()),
            );
            if previous.is_some() {
                return Err(link_error(format!(
                    "more than one `verifying` source defines function `{function_name}`"
                )));
            }
        }
    }

    // Check C source compatibility before kernel lowering erases distinctions
    // such as plain char versus unsigned char. Retain declarations once per
    // translation unit, including prototypes in files without a definition.
    use crate::languages::c::function_names::FunctionName;
    let mut function_declarations =
        BTreeMap::<&FunctionName, (&str, &syntax::CFunctionHeader)>::new();
    for (source_path, unit) in &units {
        for declaration in unit.function_declarations.values() {
            let identity = declaration.linkage_identity();
            if let Some((previous_source, previous)) = function_declarations.get(identity) {
                if !previous.compatible_with(declaration) {
                    let name = declaration.linkage_name();
                    return Err(link_error(format!(
                        "conflicting C function declarations for `{name}` in `{previous_source}` and `{source_path}`"
                    )));
                }
            } else {
                function_declarations.insert(identity, (source_path, declaration));
            }
        }
    }
    // A contract names a variadic function's variable arguments with its last
    // parameter, `...args`, exactly when C declares the function with `...`.
    for (name, variable_arguments) in external_functions {
        let Some((source_path, declaration)) =
            function_declarations.get(&FunctionName::External((*name).to_owned()))
        else {
            continue;
        };
        if declaration.is_variadic() && !variable_arguments {
            return Err(ClickError::new(format!(
                "`{name}` is declared with `...` in `{source_path}`; its `extern` contract names the variable arguments with a last parameter `...args`"
            )).with_proof_refusal(ProofRefusal::Contract));
        }
        if !declaration.is_variadic() && *variable_arguments {
            return Err(ClickError::new(format!(
                "`{name}` is not declared with `...` in `{source_path}`, so its `extern` contract has no `...args` parameter"
            )).with_proof_refusal(ProofRefusal::Contract));
        }
    }

    // Link declarations once per translation unit, including data-only files.
    // Every kernel function receives the same externally linked global layout.
    // File-scope `static` declarations stay in their own
    // translation unit and are linked below only into that unit's functions.
    let mut globals_by_source = BTreeMap::<String, BTreeMap<String, syntax::CGlobal>>::new();
    for (source_path, unit) in &units {
        let source_globals = globals_by_source.entry(source_path.clone()).or_default();
        for (name, global) in &unit.globals {
            if !global.is_file_static()
                && let Some(value) = library_values.get(name)
            {
                if global.is_defined() {
                    return Err(link_error(format!(
                        "C library value `{name}` is also defined by a verifying source"
                    )));
                }
                if !value.matches_global(global) {
                    return Err(link_error(format!(
                        "C library value `{name}` does not match the const declaration in `{source_path}`"
                    )));
                }
            }
            match source_globals.get(name) {
                Some(previous) if previous.interface_type() != global.interface_type() => {
                    return Err(link_error(format!(
                        "conflicting declarations for global `{name}`"
                    )));
                }
                Some(previous)
                    if previous.pointee_is_constant() != global.pointee_is_constant() =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for global `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != global.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for global `{name}`"
                    )));
                }
                Some(previous) if previous.is_volatile() != global.is_volatile() => {
                    return Err(link_error(format!(
                        "conflicting volatile qualifiers for global `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && global.is_initialized_definition() =>
                {
                    if previous != global {
                        return Err(link_error(format!(
                            "conflicting definitions for global `{name}` in `{source_path}`"
                        )));
                    }
                }
                _ => {
                    let merged = match source_globals.get(name) {
                        Some(previous) if previous.is_initialized_definition() => previous.clone(),
                        Some(_) if global.is_initialized_definition() => global.clone(),
                        Some(previous) if previous.is_tentative() => previous.clone(),
                        Some(previous) if previous.is_hosted_stdout() => previous.clone(),
                        None => global.clone(),
                        Some(_) => global.clone(),
                    };
                    source_globals.insert(name.clone(), merged);
                }
            }
        }
    }
    let mut globals = syntax::DeclarationMap::<syntax::CGlobal>::new();
    for source_globals in globals_by_source.values() {
        for (name, global) in source_globals {
            if global.is_file_static() {
                continue;
            }
            match globals.get(name) {
                Some(previous) if previous.interface_type() != global.interface_type() => {
                    return Err(link_error(format!(
                        "conflicting declarations for global `{name}`"
                    )));
                }
                Some(previous)
                    if previous.pointee_is_constant() != global.pointee_is_constant() =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for global `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != global.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for global `{name}`"
                    )));
                }
                Some(previous) if previous.is_volatile() != global.is_volatile() => {
                    return Err(link_error(format!(
                        "conflicting volatile qualifiers for global `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && global.is_initialized_definition() =>
                {
                    return Err(link_error(format!(
                        "multiple definitions of global `{name}`"
                    )));
                }
                _ => {
                    let merged = match globals.get(name) {
                        Some(previous) if previous.is_initialized_definition() => previous.clone(),
                        Some(_) if global.is_initialized_definition() => global.clone(),
                        Some(previous) if previous.is_tentative() => previous.clone(),
                        Some(previous) if previous.is_hosted_stdout() => previous.clone(),
                        None => global.clone(),
                        Some(_) => global.clone(),
                    };
                    globals.insert(name.clone(), merged);
                }
            }
        }
    }
    for (name, declaration) in library_values {
        if let Some(global) = globals.get(name) {
            let value = declaration.linked_value.clone().ok_or_else(|| {
                link_error(format!(
                    "C library value `{name}` requires a matching linked const declaration"
                ))
            })?;
            globals.insert(name.clone(), global.clone().with_library_value(value));
        }
    }
    if let Some((name, _)) = globals.iter().find(|(name, global)| {
        referenced_external_objects.contains(name.as_str())
            && !global.is_defined()
            && !global.is_library_value()
    }) {
        return Err(link_error(format!(
            "global `{name}` is declared `extern` but has no definition"
        )));
    }
    let mut global_arrays_by_source =
        BTreeMap::<String, BTreeMap<String, syntax::CGlobalArray>>::new();
    for (source_path, unit) in &units {
        let source_arrays = global_arrays_by_source
            .entry(source_path.clone())
            .or_default();
        for (name, array) in &unit.global_arrays {
            if globals_by_source
                .get(source_path)
                .is_some_and(|source_globals| source_globals.contains_key(name))
            {
                return Err(link_error(format!(
                    "global `{name}` conflicts with a scalar global declaration"
                )));
            }
            match source_arrays.get(name) {
                Some(previous)
                    if previous.element_type() != array.element_type()
                        || !syntax::array_shapes_compatible(previous, array) =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for global array `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != array.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for global array `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && array.is_initialized_definition() =>
                {
                    if previous != array {
                        return Err(link_error(format!(
                            "conflicting definitions for global array `{name}` in `{source_path}`"
                        )));
                    }
                }
                _ => {
                    let merged = syntax::merge_global_array_declarations(
                        source_arrays.get(name),
                        array.clone(),
                    );
                    source_arrays.insert(name.clone(), merged);
                }
            }
        }
    }
    for (source_path, source_arrays) in &global_arrays_by_source {
        if let Some((name, _)) = source_arrays
            .iter()
            .find(|(_, array)| array.is_file_static() && !array.is_defined())
        {
            return Err(link_error(format!(
                "file-scope static array `{name}` has an incomplete tentative definition but no complete definition in `{source_path}`"
            )));
        }
    }
    let mut global_arrays = syntax::DeclarationMap::<syntax::CGlobalArray>::new();
    for source_arrays in global_arrays_by_source.values() {
        for (name, array) in source_arrays {
            if array.is_file_static() {
                continue;
            }
            if globals.contains_key(name) {
                return Err(link_error(format!(
                    "global `{name}` conflicts with a scalar global declaration"
                )));
            }
            match global_arrays.get(name) {
                Some(previous)
                    if previous.element_type() != array.element_type()
                        || !syntax::array_shapes_compatible(previous, array) =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for global array `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != array.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for global array `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && array.is_initialized_definition() =>
                {
                    return Err(link_error(format!(
                        "multiple definitions of global array `{name}`"
                    )));
                }
                _ => {
                    let merged = syntax::merge_global_array_declarations(
                        global_arrays.get(name),
                        array.clone(),
                    );
                    global_arrays.insert(name.clone(), merged);
                }
            }
        }
    }
    if let Some((name, array)) = global_arrays.iter().find(|(name, array)| {
        !array.is_defined()
            && (array.is_tentative() || referenced_external_objects.contains(name.as_str()))
    }) {
        let message = if array.is_tentative() {
            format!(
                "global array `{name}` has an incomplete tentative definition but no complete definition"
            )
        } else {
            format!("global array `{name}` is declared `extern` but has no definition")
        };
        return Err(link_error(message));
    }
    let mut global_aggregates_by_source =
        BTreeMap::<String, BTreeMap<String, syntax::CGlobalAggregate>>::new();
    for (source_path, unit) in &units {
        let source_aggregates = global_aggregates_by_source
            .entry(source_path.clone())
            .or_default();
        for (name, aggregate) in &unit.global_aggregates {
            if globals_by_source
                .get(source_path)
                .is_some_and(|source_globals| source_globals.contains_key(name))
                || global_arrays_by_source
                    .get(source_path)
                    .is_some_and(|source_arrays| source_arrays.contains_key(name))
            {
                return Err(link_error(format!(
                    "global `{name}` conflicts with a scalar or array declaration"
                )));
            }
            match source_aggregates.get(name) {
                Some(previous)
                    if previous.struct_name() != aggregate.struct_name()
                        || previous.layout() != aggregate.layout() =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for aggregate global `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != aggregate.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for aggregate global `{name}`"
                    )));
                }
                Some(previous) if previous.is_file_static() != aggregate.is_file_static() => {
                    return Err(link_error(format!(
                        "conflicting linkage declarations for aggregate global `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && aggregate.is_initialized_definition() =>
                {
                    if previous != aggregate {
                        return Err(link_error(format!(
                            "conflicting definitions for aggregate global `{name}` in `{source_path}`"
                        )));
                    }
                }
                _ => {
                    let merged = match source_aggregates.get(name) {
                        Some(previous) if previous.is_initialized_definition() => previous.clone(),
                        Some(_) if aggregate.is_initialized_definition() => aggregate.clone(),
                        Some(previous) if previous.is_tentative() => previous.clone(),
                        None => aggregate.clone(),
                        Some(_) => aggregate.clone(),
                    };
                    source_aggregates.insert(name.clone(), merged);
                }
            }
        }
    }
    let mut global_aggregates = syntax::DeclarationMap::<syntax::CGlobalAggregate>::new();
    for source_aggregates in global_aggregates_by_source.values() {
        for (name, aggregate) in source_aggregates {
            if aggregate.is_file_static() {
                continue;
            }
            if globals.contains_key(name) || global_arrays.contains_key(name) {
                return Err(link_error(format!(
                    "global `{name}` conflicts with a scalar or array declaration"
                )));
            }
            match global_aggregates.get(name) {
                Some(previous)
                    if previous.struct_name() != aggregate.struct_name()
                        || previous.layout() != aggregate.layout() =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for aggregate global `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != aggregate.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for aggregate global `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && aggregate.is_initialized_definition() =>
                {
                    return Err(link_error(format!(
                        "multiple definitions of aggregate global `{name}`"
                    )));
                }
                _ => {
                    let merged = match global_aggregates.get(name) {
                        Some(previous) if previous.is_initialized_definition() => previous.clone(),
                        Some(_) if aggregate.is_initialized_definition() => aggregate.clone(),
                        Some(previous) if previous.is_tentative() => previous.clone(),
                        None => aggregate.clone(),
                        Some(_) => aggregate.clone(),
                    };
                    global_aggregates.insert(name.clone(), merged);
                }
            }
        }
    }
    if let Some((name, _)) = global_aggregates.iter().find(|(name, aggregate)| {
        referenced_external_objects.contains(name.as_str()) && !aggregate.is_defined()
    }) {
        return Err(link_error(format!(
            "aggregate global `{name}` is declared `extern` but has no definition"
        )));
    }
    let mut global_aggregate_arrays_by_source =
        BTreeMap::<String, BTreeMap<String, syntax::CGlobalAggregateArray>>::new();
    for (source_path, unit) in &units {
        let source_aggregate_arrays = global_aggregate_arrays_by_source
            .entry(source_path.clone())
            .or_default();
        for (name, aggregate) in &unit.global_aggregate_arrays {
            if globals_by_source
                .get(source_path)
                .is_some_and(|source_globals| source_globals.contains_key(name))
                || global_arrays_by_source
                    .get(source_path)
                    .is_some_and(|source_arrays| source_arrays.contains_key(name))
                || global_aggregates_by_source
                    .get(source_path)
                    .is_some_and(|source_aggregates| source_aggregates.contains_key(name))
            {
                return Err(link_error(format!(
                    "global `{name}` conflicts with a scalar, array, or aggregate declaration"
                )));
            }
            match source_aggregate_arrays.get(name) {
                Some(previous)
                    if previous.struct_name() != aggregate.struct_name()
                        || previous.layout() != aggregate.layout()
                        || !syntax::array_lengths_compatible(
                            previous.array_length(),
                            aggregate.array_length(),
                        ) =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for aggregate global array `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != aggregate.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for aggregate global array `{name}`"
                    )));
                }
                Some(previous) if previous.is_file_static() != aggregate.is_file_static() => {
                    return Err(link_error(format!(
                        "conflicting linkage declarations for aggregate global array `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && aggregate.is_initialized_definition() =>
                {
                    if previous != aggregate {
                        return Err(link_error(format!(
                            "conflicting definitions for aggregate global array `{name}` in `{source_path}`"
                        )));
                    }
                }
                _ => {
                    let merged = match source_aggregate_arrays.get(name) {
                        Some(previous) if previous.is_initialized_definition() => previous.clone(),
                        Some(_) if aggregate.is_initialized_definition() => aggregate.clone(),
                        Some(previous) if previous.is_tentative() => previous.clone(),
                        None => aggregate.clone(),
                        Some(_) => aggregate.clone(),
                    };
                    source_aggregate_arrays.insert(name.clone(), merged);
                }
            }
        }
    }
    let mut global_aggregate_arrays =
        syntax::DeclarationMap::<syntax::CGlobalAggregateArray>::new();
    for source_aggregate_arrays in global_aggregate_arrays_by_source.values() {
        for (name, aggregate) in source_aggregate_arrays {
            if aggregate.is_file_static() {
                continue;
            }
            if globals.contains_key(name)
                || global_arrays.contains_key(name)
                || global_aggregates.contains_key(name)
            {
                return Err(link_error(format!(
                    "global `{name}` conflicts with a scalar, array, or aggregate declaration"
                )));
            }
            match global_aggregate_arrays.get(name) {
                Some(previous)
                    if previous.struct_name() != aggregate.struct_name()
                        || previous.layout() != aggregate.layout()
                        || !syntax::array_lengths_compatible(
                            previous.array_length(),
                            aggregate.array_length(),
                        ) =>
                {
                    return Err(link_error(format!(
                        "conflicting declarations for aggregate global array `{name}`"
                    )));
                }
                Some(previous) if previous.is_constant() != aggregate.is_constant() => {
                    return Err(link_error(format!(
                        "conflicting const qualifiers for aggregate global array `{name}`"
                    )));
                }
                Some(previous)
                    if previous.is_initialized_definition()
                        && aggregate.is_initialized_definition() =>
                {
                    return Err(link_error(format!(
                        "multiple definitions of aggregate global array `{name}`"
                    )));
                }
                _ => {
                    let merged = match global_aggregate_arrays.get(name) {
                        Some(previous) if previous.is_initialized_definition() => previous.clone(),
                        Some(_) if aggregate.is_initialized_definition() => aggregate.clone(),
                        Some(previous) if previous.is_tentative() => previous.clone(),
                        None => aggregate.clone(),
                        Some(_) => aggregate.clone(),
                    };
                    global_aggregate_arrays.insert(name.clone(), merged);
                }
            }
        }
    }
    if let Some((name, _)) = global_aggregate_arrays.iter().find(|(name, aggregate)| {
        referenced_external_objects.contains(name.as_str()) && !aggregate.is_defined()
    }) {
        return Err(link_error(format!(
            "aggregate global array `{name}` is declared `extern` but has no definition"
        )));
    }
    // An externally linked pointer's initializer may name an object private
    // to its defining unit (`static int value; int *exposed = &value;`).
    // Resolve it there, where that name is visible, and let every other unit
    // read the resolved address rather than re-evaluate the initializer
    // against its own names.
    for source_path in units.keys() {
        let definitions = globals_by_source[source_path]
            .iter()
            .filter(|(_, global)| {
                !global.is_file_static()
                    && global.is_initialized_definition()
                    && global.interface_type().is_thin_pointer()
            })
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let array_definitions = global_arrays_by_source[source_path]
            .iter()
            .filter(|(_, array)| {
                !array.is_file_static()
                    && array.is_initialized_definition()
                    && array.element_type().is_thin_pointer()
            })
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        if definitions.is_empty() && array_definitions.is_empty() {
            continue;
        }
        let context = unit_storage_context(
            source_path,
            &globals_by_source,
            &globals,
            &global_arrays_by_source,
            &global_arrays,
            &global_aggregates_by_source,
            &global_aggregates,
            &global_aggregate_arrays_by_source,
            &global_aggregate_arrays,
        );
        for name in definitions {
            let linked = &globals[&name];
            let resolved = context
                .resolve_linked_pointer_initializer(linked)
                .map_err(|error| {
                    ClickError::new(format!(
                        "failed to resolve static initializer in `{source_path}`: {error}"
                    ))
                })?;
            if let Some(address) = resolved {
                let linked = linked.clone().with_resolved_address(address);
                globals.insert(name, linked);
            }
        }
        for name in array_definitions {
            let linked = &global_arrays[&name];
            let resolved = context
                .resolve_linked_pointer_array(linked)
                .map_err(|error| {
                    ClickError::new(format!(
                        "failed to resolve static initializer in `{source_path}`: {error}"
                    ))
                })?;
            if let Some(resolved) = resolved {
                let linked = linked.clone().with_resolved(resolved);
                global_arrays.insert(name, linked);
            }
        }
    }
    // A linked pointer can reach a literal in another translation unit,
    // including a data-only file. Keep its defining source and ordinal.
    let file_literals = units
        .values()
        .flat_map(|unit| unit.file_literals.iter().cloned())
        .collect::<std::sync::Arc<[_]>>();
    // Each function receives its own view of the linked objects; persistent
    // maps make that view O(1) to take and O(log n) per private object.
    parsed = parsed
        .into_iter()
        .map(|(name, (source_path, function))| {
            let mut visible_globals = globals.clone();
            if !globals_by_source
                .get(&source_path)
                .is_some_and(|objects| objects.contains_key("stdout"))
                && visible_globals
                    .get("stdout")
                    .is_some_and(syntax::CGlobal::is_hosted_stdout)
            {
                visible_globals.remove("stdout");
            }
            let mut visible_global_arrays = global_arrays.clone();
            let mut visible_global_aggregates = global_aggregates.clone();
            let mut visible_global_aggregate_arrays = global_aggregate_arrays.clone();
            if let Some(source_globals) = globals_by_source.get(&source_path) {
                for (global_name, global) in source_globals {
                    if global.is_file_static() {
                        visible_globals.insert(global_name.clone(), global.clone());
                    }
                }
            }
            if let Some(source_arrays) = global_arrays_by_source.get(&source_path) {
                for (array_name, array) in source_arrays {
                    if array.is_file_static() {
                        visible_global_arrays.insert(array_name.clone(), array.clone());
                    }
                }
            }
            if let Some(source_aggregates) = global_aggregates_by_source.get(&source_path) {
                for (aggregate_name, aggregate) in source_aggregates {
                    if aggregate.is_file_static() {
                        visible_global_aggregates.insert(aggregate_name.clone(), aggregate.clone());
                    }
                }
            }
            if let Some(source_aggregate_arrays) =
                global_aggregate_arrays_by_source.get(&source_path)
            {
                for (aggregate_name, aggregate) in source_aggregate_arrays {
                    if aggregate.is_file_static() {
                        visible_global_aggregate_arrays
                            .insert(aggregate_name.clone(), aggregate.clone());
                    }
                }
            }
            (
                name,
                (
                    source_path,
                    function
                        .with_file_literals(file_literals.clone())
                        .with_global_storage(
                            visible_globals,
                            visible_global_arrays,
                            visible_global_aggregates,
                            visible_global_aggregate_arrays,
                        )
                        .with_shared_static_storage(has_threads),
                ),
            )
        })
        .collect();

    for (source_path, function) in parsed.values() {
        function.validate_static_initializers().map_err(|error| {
            ClickError::new(format!(
                "failed to resolve static initializer in `{source_path}`: {error}"
            ))
        })?;
    }

    if parsed.contains_key("main") {
        let mut storage_functions = if build_storage {
            parsed
                .values()
                .map(|(_, function)| function.to_kernel_static_storage(function.name() == "main"))
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        // Main already supplies the linked external objects and its own
        // translation unit's private objects. Visit each remaining unit's
        // declarations once, including data-only files; do not copy every
        // function body or its whole visible global map at startup.
        let main_source = &parsed["main"].0;
        for source_path in units.keys().filter(|path| *path != main_source) {
            let storage = unit_storage_context(
                source_path,
                &globals_by_source,
                &globals,
                &global_arrays_by_source,
                &global_arrays,
                &global_aggregates_by_source,
                &global_aggregates,
                &global_aggregate_arrays_by_source,
                &global_aggregate_arrays,
            )
            .with_shared_static_storage(has_threads);
            storage
                .validate_static_initializers()
                .map_err(|error| ClickError::new(error.to_string()))?;
            if build_storage {
                storage_functions.push(storage.to_kernel_static_storage(true));
            }
        }
        if build_storage {
            let _timing = VerificationTimingPhase::new("program-entry storage");
            parsed
                .get_mut("main")
                .expect("main was found")
                .1
                .initialize_program_storage(storage_functions)
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "verification budget exhausted inside {}",
                        instrumentation::deadline_context()
                    ))
                })?;
        }
    }
    Ok(parsed)
}

/// One translation unit's view of file-scope storage: its own private
/// objects and the linked externally visible ones. It names that unit's
/// objects without any function, so data-only files have one too.
#[allow(clippy::too_many_arguments)]
fn unit_storage_context(
    source_path: &str,
    globals_by_source: &BTreeMap<String, BTreeMap<String, syntax::CGlobal>>,
    globals: &syntax::DeclarationMap<syntax::CGlobal>,
    global_arrays_by_source: &BTreeMap<String, BTreeMap<String, syntax::CGlobalArray>>,
    global_arrays: &syntax::DeclarationMap<syntax::CGlobalArray>,
    global_aggregates_by_source: &BTreeMap<String, BTreeMap<String, syntax::CGlobalAggregate>>,
    global_aggregates: &syntax::DeclarationMap<syntax::CGlobalAggregate>,
    global_aggregate_arrays_by_source: &BTreeMap<
        String,
        BTreeMap<String, syntax::CGlobalAggregateArray>,
    >,
    global_aggregate_arrays: &syntax::DeclarationMap<syntax::CGlobalAggregateArray>,
) -> crate::languages::interface::ImportedFunction {
    fn visible<T: Clone>(
        own: &BTreeMap<String, T>,
        linked: &syntax::DeclarationMap<T>,
        is_file_static: impl Fn(&T) -> bool,
    ) -> syntax::DeclarationMap<T> {
        own.iter()
            .map(|(name, object)| {
                let object = if is_file_static(object) {
                    object
                } else {
                    &linked[name]
                };
                (name.clone(), object.clone())
            })
            .collect()
    }
    crate::languages::interface::ImportedFunction::external(
        crate::languages::interface::InterfaceType::Void,
        String::new(),
        vec![],
    )
    .with_global_storage(
        visible(&globals_by_source[source_path], globals, |object| {
            object.is_file_static()
        }),
        visible(
            &global_arrays_by_source[source_path],
            global_arrays,
            |object| object.is_file_static(),
        ),
        visible(
            &global_aggregates_by_source[source_path],
            global_aggregates,
            |object| object.is_file_static(),
        ),
        visible(
            &global_aggregate_arrays_by_source[source_path],
            global_aggregate_arrays,
            |object| object.is_file_static(),
        ),
    )
}

/// The layouts, nameable objects and per-function tables of the verifying C
/// translation units.
pub(super) fn c_layouts(
    verifying_paths: Vec<String>,
    c_sources: &ProgramSourceContext<'_>,
    target: CTarget,
) -> Result<parser::ProgramLayouts, ClickError> {
    if let ProgramSource::PreparedC {
        imports,
        duplicates,
        ..
    } = &c_sources.source
    {
        if *duplicates {
            return Err(ClickError::new(
                "prepared imports contain duplicate logical translation-unit sources",
            ));
        }
        let expected = verifying_paths.iter().cloned().collect::<BTreeSet<_>>();
        let actual = imports
            .iter()
            .map(|import| import.logical_source().to_string())
            .collect::<BTreeSet<_>>();
        if expected != actual {
            return Err(ClickError::new(format!(
                "prepared import logical sources must exactly match verifying clauses (expected {}, received {})",
                expected.iter().cloned().collect::<Vec<_>>().join(", "),
                actual.iter().cloned().collect::<Vec<_>>().join(", "),
            )));
        }
    }
    let mut tables = parser::ProgramLayouts {
        plain_char: Some(target.plain_char()),
        int64_t_rank: Some(target.int64_t_rank()),
        ..Default::default()
    };
    // The C call graph over every verified function, for the recursion
    // peers an expression `decreases` measure ranks.
    let mut calls = BTreeMap::<String, BTreeSet<String>>::new();
    let mut frontend_contracts = BTreeMap::<String, String>::new();
    for source_path in verifying_paths {
        let unit = parse_c_source_unit(&source_path, c_sources, target)?;
        let check_header = |name: &str| -> Result<(), ClickError> {
            if let Some(header) = syntax::required_library_header(name)
                && !unit.builtin_concurrency_declarations.contains(name)
            {
                return Err(ClickError::new(format!(
                    "the C generic operation `{name}` requires Click's built-in `<{header}>` in `{source_path}`"
                )).with_kind(ClickErrorKind::Type));
            }
            Ok(())
        };
        for global in unit
            .globals
            .values()
            .filter(|global| global.can_supply_library_value())
        {
            let values = std::sync::Arc::make_mut(&mut tables.c_library_globals);
            let ordinal = values.len() as u64;
            values
                .entry(global.name().to_owned())
                .or_insert_with(|| (global.clone(), ordinal));
        }
        if unit
            .globals
            .get("stdout")
            .is_some_and(syntax::CGlobal::is_hosted_stdout)
        {
            tables.library_modules.insert("library/c/stdio.click");
        }
        tables
            .qualified_objects
            .insert(source_path.clone(), unit_qualified_objects(&unit));
        for (name, layout) in &unit.structs {
            if let Some(previous) = tables.struct_layouts.insert(name.clone(), layout.clone())
                && previous != *layout
            {
                return Err(ClickError::new(format!(
                    "conflicting declarations for struct `{name}`"
                )));
            }
        }
        // A name two verified sources alias to different types is not one a
        // head can write.
        for (name, typedef) in &unit.head_typedefs {
            let entry = tables
                .c_typedefs
                .entry(name.clone())
                .or_insert_with(|| typedef.clone());
            if entry != typedef {
                *entry = syntax::CHeadTypedef::Other;
            }
        }
        for (name, layout) in &unit.unions {
            if let Some(previous) = tables.union_layouts.insert(name.clone(), layout.clone())
                && previous != *layout
            {
                return Err(ClickError::new(format!(
                    "conflicting declarations for union `{name}`"
                )));
            }
        }
        tables.library_modules.extend(
            unit.function_declarations
                .values()
                .filter_map(syntax::library_contract_module),
        );
        let hosted_stdout = unit
            .globals
            .get("stdout")
            .is_some_and(syntax::CGlobal::is_hosted_stdout);
        for (name, header) in &unit.function_declarations {
            check_header(header.linkage_name())?;
            if let Some(contract) = syntax::library_interface_contract(header, hosted_stdout) {
                frontend_contracts
                    .entry(name.clone())
                    .or_insert_with(|| contract.to_string());
            }
        }
        tables.register_file_static_bindings(&unit);
        tables.register_string_literals(&unit.file_literals);
        record_declaration_tables(&mut tables, &unit);
        for function in &unit.functions {
            tables.qualified_functions.insert(
                (source_path.clone(), function.source_name().to_string()),
                parser::QualifiedFunction {
                    execution: function.name().to_string(),
                    signature: None,
                },
            );
        }
        for (name, header) in &unit.function_declarations {
            let Some(signature) = syntax::function_address_signature(header) else {
                continue;
            };
            let execution = if let Some(target) = tables
                .qualified_functions
                .get_mut(&(source_path.clone(), name.clone()))
            {
                target.signature = Some(signature);
                target.execution.clone()
            } else {
                name.clone()
            };
            let address = Some((execution, signature));
            tables
                .function_addresses
                .entry(name.clone())
                .and_modify(|previous| {
                    if *previous != address {
                        *previous = None;
                    }
                })
                .or_insert(address);
        }
        for function in &unit.functions {
            tables.register_local_bindings(function);
            tables.register_string_literals(function.string_literals());
            let callees = calls.entry(function.source_name().to_string()).or_default();
            for callee in super::c_statement_calls(function) {
                check_header(&callee)?;
                callees.insert(callee);
            }
            record_function_tables(&mut tables, function);
        }
    }
    // A call needs no declaration in Click's C: a call to a library
    // function the program does not define brings its contract too.
    tables.library_modules.extend(
        calls
            .values()
            .flatten()
            .filter(|callee| !calls.contains_key(callee.as_str()))
            .filter_map(|callee| syntax::library_contract_module_named(callee)),
    );
    if tables.library_modules.contains("library/c/stdio.click") {
        tables
            .frontend_contracts
            .push_str(include_str!("../../../library/c/stdio.interface.click"));
    }
    tables
        .frontend_contracts
        .extend(frontend_contracts.into_values());
    tables.recursion_peers = crate::kernel::recursive_component_peers(&calls);
    Ok(tables)
}

fn c_parse_error_kind(error: &syntax::CSyntaxError) -> ClickErrorKind {
    if error.limit_exceeded() {
        ClickErrorKind::Internal
    } else {
        ClickErrorKind::Syntax
    }
}

fn c_source_error_kind(error: &crate::languages::c::source::CSourceError) -> ClickErrorKind {
    use crate::languages::c::source::CSourceErrorKind;
    match error.kind {
        CSourceErrorKind::Syntax => ClickErrorKind::Syntax,
        CSourceErrorKind::Unsupported => ClickErrorKind::Unsupported,
    }
}

pub(super) fn parse_c_source_unit(
    source_path: &str,
    c_sources: &ProgramSourceContext<'_>,
    target: CTarget,
) -> Result<Arc<syntax::CTranslationUnit>, ClickError> {
    crate::languages::check_not_cpp_name(source_path)
        .map_err(|error| ClickError::new(error).with_kind(ClickErrorKind::Unsupported))?;
    if let Some(import) = c_sources.prepared_c_import(source_path)
        && import.target() != target
    {
        return Err(ClickError::new(format!(
            "compiler-prepared C source `{source_path}` targets `{}`, but the sidecar selects `{}`",
            import.target().name(),
            target.name()
        )));
    }
    if let Some(unit) = c_sources.parsed_units.borrow().get(source_path) {
        return Ok(Arc::clone(unit));
    }
    let unit = if let ProgramSource::Bundle(bundle) = &c_sources.source {
        let expanded =
            crate::languages::c::source::expand_includes_for_target(source_path, bundle, target)
                .map_err(|error| {
                    ClickError::new(format!(
                        "failed to resolve includes for C source `{source_path}`: {error}"
                    ))
                    .with_kind(c_source_error_kind(&error))
                })?;
        for header_path in expanded.dependencies() {
            let header = crate::languages::c::source::expand_includes_for_target(
                header_path,
                bundle,
                target,
            )
            .map_err(|error| {
                ClickError::new(format!(
                    "failed to resolve includes for C header `{header_path}`: {error}"
                ))
                .with_kind(c_source_error_kind(&error))
            })?;
            let header_line_map = header
                .line_map()
                .in_containers(&c_sources.c_source_containers);
            syntax::validate_header_with_interfaces(
                header.source(),
                &header_line_map,
                target,
                &c_sources.interface_candidates,
                crate::surface::validation::variadic_types,
            )
            .map_err(|error| {
                ClickError::new(format!("failed to parse C header `{header_path}`: {error}"))
                    .with_kind(c_parse_error_kind(&error))
            })?;
        }
        let line_map = expanded
            .line_map()
            .in_containers(&c_sources.c_source_containers);
        syntax::parse_translation_unit_for_target(
            expanded.source(),
            source_path,
            &line_map,
            target,
            &c_sources.interface_candidates,
            crate::surface::validation::variadic_types,
        )
        .map_err(|error| {
            ClickError::new(format!("failed to parse C source `{source_path}`: {error}"))
                .with_kind(c_parse_error_kind(&error))
        })?
    } else {
        #[cfg(test)]
        c_sources
            .prepared_parse_count
            .set(c_sources.prepared_parse_count.get() + 1);
        let import = c_sources.prepared_c_import(source_path).ok_or_else(|| {
                ClickError::new(format!(
                    "import configuration has no prepared translation unit for verifying source `{source_path}`"
                ))
            })?;
        syntax::parse_translation_unit_for_import_target(
            import.source(),
            import.logical_source(),
            import.source_map(),
            import.promise_attributes(),
            target,
            &c_sources.interface_candidates,
            crate::surface::validation::variadic_types,
        )
        .map_err(|error| {
            ClickError::new(format!(
                "failed to parse compiler-prepared C source `{source_path}`: {error}"
            ))
            .with_kind(c_parse_error_kind(&error))
        })?
    };
    let unit = Arc::new(unit);
    c_sources
        .parsed_units
        .borrow_mut()
        .insert(source_path.to_string(), Arc::clone(&unit));
    Ok(unit)
}

/// A qualified scalar name denotes its storage read in the selected state,
/// including `old` and recorded states, rather than one fixed input value.
fn qualified_scalar_read(
    address: ProgramValue,
    value_type: ProgramType,
    pointee_constant: bool,
    pointee_volatile: bool,
) -> ProgramExpression {
    let read = ProgramExpression::TypedLoad {
        pointer: Box::new(ProgramExpression::value(address)),
        value_type,
        volatile: false,
        pointee_constant,
        access_class: None,
        source: Default::default(),
    };
    if value_type.is_object_pointer() && pointee_volatile {
        ProgramExpression::Cast {
            expression: Box::new(read),
            target_type: value_type,
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct_size: None,
            pointee_volatile: true,
            pointee_constant,
            explicit_qualification: false,
        }
    } else {
        read
    }
}

/// The globals and function statics of one translation unit a contract may
/// name: `name`, or `function::name` for a static.
pub(super) fn unit_qualified_objects(
    unit: &syntax::CTranslationUnit,
) -> BTreeMap<String, parser::QualifiedCObject> {
    let mut objects = BTreeMap::new();
    for (name, global) in &unit.globals {
        let pointer_type = global.interface_type().ptr();
        let pointer = SymbolicMemory::global_pointer(global.kernel_name());
        let address = ProgramValue::typed_pointer(pointer, pointer_type.to_kernel_type());
        let expression = qualified_scalar_read(
            address,
            global.interface_type().to_kernel_type(),
            global.pointee_is_constant(),
            global.pointee_is_volatile(),
        );
        objects.insert(
            name.clone(),
            parser::QualifiedCObject {
                expression,
                address: Some(ProgramExpression::value(ProgramValue::typed_pointer(
                    SymbolicMemory::global_pointer(global.kernel_name()),
                    pointer_type.to_kernel_type(),
                ))),
                declaration: StorageDeclaration::Complete(global.interface_type().to_kernel_type()),
                ambiguous: false,
            },
        );
    }
    for (name, array) in &unit.global_arrays {
        let pointer_type = array.row_type().ptr();
        objects.insert(
            name.clone(),
            parser::QualifiedCObject {
                expression: ProgramExpression::value(ProgramValue::typed_pointer(
                    SymbolicMemory::global_pointer(array.kernel_name()),
                    pointer_type.to_kernel_type(),
                )),
                address: None,
                declaration: array.into(),
                ambiguous: false,
            },
        );
    }
    for (name, aggregate) in &unit.global_aggregates {
        objects.insert(
            name.clone(),
            parser::QualifiedCObject {
                expression: ProgramExpression::value(ProgramValue::typed_pointer(
                    SymbolicMemory::global_pointer(aggregate.kernel_name()),
                    ProgramType::struct_type(aggregate.struct_name()).ptr(),
                )),
                address: None,
                declaration: StorageDeclaration::Complete(ProgramType::struct_type(
                    aggregate.struct_name(),
                )),
                ambiguous: false,
            },
        );
    }
    for (name, aggregate_array) in &unit.global_aggregate_arrays {
        if let Some(length) = aggregate_array.array_length() {
            objects.insert(
                name.clone(),
                parser::QualifiedCObject {
                    expression: ProgramExpression::value(ProgramValue::typed_pointer(
                        SymbolicMemory::global_pointer(aggregate_array.kernel_name()),
                        ProgramType::struct_type(aggregate_array.struct_name()).ptr(),
                    )),
                    address: None,
                    declaration: StorageDeclaration::Complete(
                        ProgramType::struct_type(aggregate_array.struct_name()).array(length),
                    ),
                    ambiguous: false,
                },
            );
        }
    }
    for function in &unit.functions {
        let mut names = BTreeMap::<&str, usize>::new();
        for name in function
            .static_locals()
            .values()
            .map(|object| object.name())
            .chain(
                function
                    .static_arrays()
                    .values()
                    .map(|object| object.name()),
            )
            .chain(
                function
                    .static_aggregates()
                    .values()
                    .map(|object| object.name()),
            )
            .chain(
                function
                    .static_aggregate_arrays()
                    .values()
                    .map(|object| object.name()),
            )
        {
            *names.entry(name).or_default() += 1;
        }
        for local in function.static_locals().values() {
            let pointer_type = local.interface_type().ptr();
            let pointer = SymbolicMemory::static_pointer(function.name(), local.kernel_name());
            let address = ProgramValue::typed_pointer(pointer, pointer_type.to_kernel_type());
            let expression = qualified_scalar_read(
                address,
                local.interface_type().to_kernel_type(),
                local.pointee_is_constant(),
                local.pointee_is_volatile(),
            );
            objects.insert(
                format!("{}::{}", function.name(), local.name()),
                parser::QualifiedCObject {
                    expression,
                    address: Some(ProgramExpression::value(ProgramValue::typed_pointer(
                        SymbolicMemory::static_pointer(function.name(), local.kernel_name()),
                        pointer_type.to_kernel_type(),
                    ))),
                    declaration: StorageDeclaration::Complete(
                        local.interface_type().to_kernel_type(),
                    ),
                    ambiguous: names[local.name()] > 1,
                },
            );
        }
        for array in function.static_arrays().values() {
            let pointer_type = array
                .interface_type()
                .array_element_type()
                .expect("static array")
                .ptr();
            objects.insert(
                format!("{}::{}", function.name(), array.name()),
                parser::QualifiedCObject {
                    expression: ProgramExpression::value(ProgramValue::typed_pointer(
                        SymbolicMemory::static_pointer(function.name(), array.kernel_name()),
                        pointer_type.to_kernel_type(),
                    )),
                    address: None,
                    declaration: StorageDeclaration::Complete(
                        array.interface_type().to_kernel_type(),
                    ),
                    ambiguous: names[array.name()] > 1,
                },
            );
        }
        for aggregate in function.static_aggregates().values() {
            objects.insert(
                format!("{}::{}", function.name(), aggregate.name()),
                parser::QualifiedCObject {
                    expression: ProgramExpression::value(ProgramValue::typed_pointer(
                        SymbolicMemory::static_pointer(function.name(), aggregate.kernel_name()),
                        ProgramType::struct_type(aggregate.struct_name()).ptr(),
                    )),
                    address: None,
                    declaration: StorageDeclaration::Complete(ProgramType::struct_type(
                        aggregate.struct_name(),
                    )),
                    ambiguous: names[aggregate.name()] > 1,
                },
            );
        }
        for aggregate_array in function.static_aggregate_arrays().values() {
            objects.insert(
                format!("{}::{}", function.name(), aggregate_array.name()),
                parser::QualifiedCObject {
                    expression: ProgramExpression::value(ProgramValue::typed_pointer(
                        SymbolicMemory::static_pointer(
                            function.name(),
                            aggregate_array.kernel_name(),
                        ),
                        ProgramType::struct_type(aggregate_array.struct_name()).ptr(),
                    )),
                    address: None,
                    declaration: StorageDeclaration::Complete(
                        aggregate_array.interface_type().to_kernel_type(),
                    ),
                    ambiguous: false,
                },
            );
        }
    }
    objects
}

/// Records the program objects a declared function's `extern` contract may
/// name: the externally linked file-scope objects of a unit that declares
/// it. A contract reads them at the call, as it
/// reads its parameters. A function this unit defines gets its own tables
/// from [`record_function_tables`]; a declaration in several units sees the
/// objects of each.
fn record_declaration_tables(tables: &mut parser::ProgramLayouts, unit: &syntax::CTranslationUnit) {
    let defined = unit
        .functions
        .iter()
        .map(|function| function.source_name().to_string())
        .collect::<BTreeSet<_>>();
    let aggregates: BTreeMap<_, StorageDeclaration> = unit
        .global_arrays
        .values()
        .filter(|object| !object.is_file_static())
        .map(|object| (object.name().to_string(), object.into()))
        .chain(
            unit.global_aggregates
                .values()
                .filter(|object| !object.is_file_static())
                .map(|object| (object.name().to_string(), object.into())),
        )
        .chain(
            unit.global_aggregate_arrays
                .values()
                .filter(|object| !object.is_file_static())
                .map(|object| (object.name().to_string(), object.into())),
        )
        .collect();
    let visible = unit
        .globals
        .values()
        .filter(|object| !object.is_file_static())
        .map(|object| object.name().to_string())
        .chain(aggregates.keys().cloned())
        .collect::<BTreeSet<_>>();
    let booleans = unit
        .globals
        .values()
        .filter(|object| !object.is_file_static() && object.interface_type() == InterfaceType::Bool)
        .map(|object| object.name().to_string())
        .collect::<BTreeSet<_>>();
    let library_names = unit
        .globals
        .values()
        .filter(|global| global.can_supply_library_value())
        .map(|global| global.name().to_owned())
        .collect::<BTreeSet<_>>();
    for name in unit.function_declarations.keys() {
        if defined.contains(name) {
            continue;
        }
        let names = tables.program_object_names.entry(name.clone()).or_default();
        std::sync::Arc::make_mut(names).extend(visible.iter().cloned());
        if !booleans.is_empty() {
            tables
                .boolean_objects
                .entry(name.clone())
                .or_default()
                .extend(booleans.iter().cloned());
        }
        if !aggregates.is_empty() {
            tables
                .object_declarations
                .entry(name.clone())
                .or_default()
                .extend(aggregates.iter().map(|(name, ty)| (name.clone(), *ty)));
        }
        if !library_names.is_empty() {
            let names = tables
                .c_library_names_by_function
                .entry(name.clone())
                .or_default();
            std::sync::Arc::make_mut(names).extend(library_names.iter().cloned());
        }
    }
}

/// Records the objects, array shapes and locals of one C function that its
/// contract may name.
pub(super) fn record_function_tables(
    tables: &mut parser::ProgramLayouts,
    function: &crate::languages::interface::ImportedFunction,
) {
    let mut names: BTreeSet<String> = function
        .globals()
        .keys()
        .chain(function.global_arrays().keys())
        .chain(function.global_aggregates().keys())
        .chain(function.global_aggregate_arrays().keys())
        .cloned()
        .chain(
            function
                .static_locals()
                .values()
                .map(|object| object.name().to_string()),
        )
        .chain(
            function
                .static_arrays()
                .values()
                .map(|object| object.name().to_string()),
        )
        .chain(
            function
                .static_aggregates()
                .values()
                .map(|object| object.name().to_string()),
        )
        .chain(
            function
                .static_aggregate_arrays()
                .values()
                .map(|object| object.name().to_string()),
        )
        .collect();
    let mut library_names = function
        .globals()
        .values()
        .filter(|global| global.can_supply_library_value())
        .map(|global| global.name().to_owned())
        .collect::<BTreeSet<_>>();
    for parameter in function.parameters() {
        library_names.remove(parameter.name());
    }
    for name in function
        .static_locals()
        .keys()
        .chain(function.static_arrays().keys())
        .chain(function.static_aggregates().keys())
        .chain(function.static_aggregate_arrays().keys())
    {
        library_names.remove(name.source_name());
    }
    // Statement states can name locals at the recorded boundary. Index
    // their declarations once, alongside the function's ambient objects;
    // state lowering still checks whether each local is available there.
    // A local that shares a file-scope object's spelling leaves a contract's
    // bare name to that object.
    let ambient = names.clone();
    let mut locals = BTreeSet::new();
    let mut pending = vec![function.body()];
    while let Some(statement) = pending.pop() {
        match statement {
            syntax::CStatement::Declare { name, .. }
            | syntax::CStatement::DeclareStructValue { name, .. } => {
                library_names.remove(name.source_name());
                names.insert(name.source_name().to_owned());
                if !ambient.contains(name.source_name()) {
                    locals.insert(name.source_name().to_owned());
                }
            }
            syntax::CStatement::Seq(first, second) => {
                pending.push(second);
                pending.push(first);
            }
            syntax::CStatement::If {
                then_branch,
                else_branch,
                ..
            } => {
                pending.push(else_branch);
                pending.push(then_branch);
            }
            syntax::CStatement::While { test, body, .. }
            | syntax::CStatement::DoWhile { test, body, .. } => {
                pending.push(body);
                if let Some(test) = test {
                    pending.push(test);
                }
            }
            syntax::CStatement::Label {
                statement: body, ..
            } => pending.push(body),
            syntax::CStatement::For {
                test,
                initializer,
                body,
                step,
                ..
            } => {
                pending.push(step);
                pending.push(body);
                pending.push(initializer);
                if let Some(test) = test {
                    pending.push(test);
                }
            }
            syntax::CStatement::Switch { cases, .. } => {
                pending.extend(cases.iter().map(syntax::CSwitchCase::body));
            }
            _ => {}
        }
    }
    if !library_names.is_empty()
        || tables
            .c_library_names_by_function
            .contains_key(function.source_name())
    {
        let library_names = std::sync::Arc::new(library_names);
        tables
            .c_library_names_by_function
            .insert(function.source_name().to_owned(), library_names.clone());
        tables
            .c_library_names_by_function
            .insert(function.name().to_owned(), library_names);
    }
    let locals = std::sync::Arc::new(locals);
    tables
        .local_object_names
        .insert(function.source_name().to_string(), locals.clone());
    tables
        .local_object_names
        .insert(function.name().to_string(), locals);
    let names = std::sync::Arc::new(names);
    tables
        .program_object_names
        .insert(function.source_name().to_string(), names.clone());
    tables
        .program_object_names
        .insert(function.name().to_string(), names);
    let locals = parser::FunctionLocals::for_function(function);
    let declarations = function.global_declarations();
    let booleans = declarations.boolean_names().collect::<BTreeSet<_>>();
    if !booleans.is_empty() {
        tables
            .boolean_objects
            .insert(function.name().to_string(), booleans);
    }
    tables.object_declarations.insert(
        function.name().to_string(),
        declarations
            .named_aggregates()
            .chain(locals.struct_values())
            .collect(),
    );
    // A sidecar names a function by its source spelling, and an
    // internal-linkage function is indexed under its translation unit,
    // so keying this by the kernel name hid every inline function's
    // locals and read an eight-byte member as a four-byte one. Two
    // definitions sharing one source spelling leave no layouts rather
    // than guessing between them.
    if function.name() != function.source_name() {
        tables
            .function_locals
            .insert(function.name().to_string(), locals.clone());
    }
    match tables
        .function_locals
        .entry(function.source_name().to_string())
    {
        std::collections::btree_map::Entry::Vacant(entry) => {
            entry.insert(locals);
        }
        std::collections::btree_map::Entry::Occupied(mut entry) => {
            let common = entry.get().common_with(&locals);
            entry.insert(common);
        }
    }
}

pub(super) fn validate_modeled_pthread_binding(
    units: &BTreeMap<String, Arc<syntax::CTranslationUnit>>,
) -> Result<(), ClickError> {
    let header_source = BTreeMap::from([(
        "__click_modeled_pthread_reference.c",
        "#include <pthread.h>\n#include <stdatomic.h>\n",
    )]);
    let reference = crate::languages::c::source::expand_includes_for_target(
        "__click_modeled_pthread_reference.c",
        &header_source,
        CTarget::X86_64LinuxUserspace,
    )
    .map_err(|error| {
        ClickError::new(format!("invalid built-in pthread model: {error}"))
            .with_kind(ClickErrorKind::Internal)
    })?;
    let reference = syntax::parse_translation_unit_for_target(
        reference.source(),
        "__click_modeled_pthread_reference.c",
        reference.line_map(),
        CTarget::X86_64LinuxUserspace,
        &BTreeSet::new(),
        crate::surface::validation::variadic_types,
    )
    .map_err(|error| {
        ClickError::new(format!("invalid built-in pthread model: {error}"))
            .with_kind(ClickErrorKind::Internal)
    })?;

    let mut found_pthread = BTreeSet::new();
    for (source_path, unit) in units {
        for name in crate::languages::c::thread_runtime::modeled_pthread_functions() {
            if unit.shadowed_pthread_names.contains(name) {
                return Err(ClickError::new(format!(
                    "modeled-pthread binding refuses local shadowing of `{name}` in `{source_path}`"
                )));
            }
            if unit
                .functions
                .iter()
                .any(|function| function.name() == name)
            {
                return Err(ClickError::new(format!(
                    "modeled-pthread binding refuses local definition of `{name}` in `{source_path}`"
                )));
            }
            let Some(declaration) = unit.function_declarations.get(name) else {
                continue;
            };
            if !unit.builtin_concurrency_declarations.contains(name) {
                return Err(ClickError::new(format!(
                    "modeled-pthread binding requires `{name}` from Click's built-in `<pthread.h>` in `{source_path}`"
                )));
            }
            let expected = &reference.function_declarations[name];
            if !declaration.compatible_with(expected) {
                return Err(ClickError::new(format!(
                    "modeled-pthread binding found noncanonical `{name}` declaration in `{source_path}`"
                )));
            }
            found_pthread.insert(name);
        }
        // The atomic operations the runtime models are optional, but when a
        // unit names one it is Click's own `<stdatomic.h>` declaration:
        // a program's own function of that name is never modeled.
        for name in [
            crate::languages::c::thread_runtime::ATOMIC_INIT_NAME,
            crate::languages::c::thread_runtime::ATOMIC_STORE_NAME,
            crate::languages::c::thread_runtime::ATOMIC_LOAD_NAME,
        ] {
            if unit
                .functions
                .iter()
                .any(|function| function.name() == name)
            {
                return Err(ClickError::new(format!(
                    "modeled-pthread binding refuses local definition of `{name}` in `{source_path}`"
                )));
            }
            let Some(declaration) = unit.function_declarations.get(name) else {
                continue;
            };
            if !unit.builtin_concurrency_declarations.contains(name)
                || !declaration.compatible_with(&reference.function_declarations[name])
            {
                return Err(ClickError::new(format!(
                    "modeled-pthread binding requires `{name}` from Click's built-in `<stdatomic.h>` in `{source_path}`"
                )));
            }
        }
        for function in &unit.functions {
            validate_modeled_pthread_calls(function.body(), source_path)?;
        }
    }
    if found_pthread.len() != 6 {
        return Err(ClickError::new(
            "modeled-pthread binding requires selected `<pthread.h>` declarations",
        ));
    }
    Ok(())
}

/// The source names of the file-scope C objects of every verified translation
/// unit: scalars, arrays, aggregates and aggregate arrays. A bare name in an
/// annotation that no parameter or binding shadows resolves to one of these.
/// A compiler-prepared program has no translation units to list here; its
/// objects are reached through qualified names, which need no list.
pub(super) fn file_scope_object_names(
    click_source: &str,
    c_sources: &ProgramSourceContext<'_>,
    target: CTarget,
) -> Result<BTreeSet<String>, ClickError> {
    let mut names = BTreeSet::new();
    if matches!(c_sources.source, ProgramSource::Program { .. }) {
        return Ok(names);
    }
    for source_path in super::verifying_source_paths(click_source)? {
        let unit = parse_c_source_unit(&source_path, c_sources, target)?;
        names.extend(unit.globals.keys().cloned());
        names.extend(unit.global_arrays.keys().cloned());
        names.extend(unit.global_aggregates.keys().cloned());
        names.extend(unit.global_aggregate_arrays.keys().cloned());
    }
    Ok(names)
}
