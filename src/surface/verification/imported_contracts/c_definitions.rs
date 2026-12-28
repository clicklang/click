//! Compares the C definition an imported contract would be used for with the
//! one it was proved for.

use super::*;

/// The functions of one unit, by linker name and by the name the source gives.
struct Functions {
    unit: Arc<syntax::CTranslationUnit>,
    by_key: BTreeMap<String, usize>,
    by_source_name: BTreeMap<String, Vec<usize>>,
}

impl Functions {
    fn new(unit: Arc<syntax::CTranslationUnit>) -> Self {
        let mut by_key = BTreeMap::new();
        let mut by_source_name = BTreeMap::<_, Vec<_>>::new();
        for (position, function) in unit.functions.iter().enumerate() {
            record_step();
            by_key.entry(function.name().to_owned()).or_insert(position);
            (by_source_name
                .entry(function.source_name().to_owned())
                .or_default())
            .push(position);
        }
        Self {
            unit,
            by_key,
            by_source_name,
        }
    }

    fn get(&self, key: &str) -> Option<&ImportedFunction> {
        self.by_key
            .get(key)
            .map(|position| &self.unit.functions[*position])
    }
}

/// The files of one sidecar that define each function with external linkage,
/// the first file first.
type Owners = Arc<BTreeMap<String, String>>;

/// What the contracts compared so far have already shown. Each file is
/// indexed once, and each function is compared once for one imported sidecar.
#[derive(Default)]
pub(super) struct Compared {
    functions: BTreeMap<usize, Arc<Functions>>,
    our_owners: Option<Owners>,
    /// By imported sidecar and the file of this one its files are parsed as.
    their_owners: BTreeMap<(String, String), Owners>,
    /// The sidecar, this sidecar's file and the imported one's.
    files: BTreeSet<(String, String, String)>,
    /// The sidecar and function, with both files for a name local to a file.
    same: BTreeSet<(String, String, Option<(String, String)>)>,
}

fn is_local(key: &str) -> bool {
    crate::languages::c::function_names::source_spelling(key) != key
}

fn owners<'p>(
    paths: impl IntoIterator<Item = &'p String>,
    mut functions: impl FnMut(&str) -> Result<Arc<Functions>, String>,
) -> Result<Owners, String> {
    let mut owners = BTreeMap::new();
    for path in paths {
        for key in functions(path)?.by_key.keys().filter(|key| !is_local(key)) {
            record_step();
            owners.entry(key.clone()).or_insert_with(|| path.clone());
        }
    }
    Ok(Arc::new(owners))
}

impl Compared {
    fn functions(
        &mut self,
        unit: Result<Arc<syntax::CTranslationUnit>, String>,
    ) -> Result<Arc<Functions>, String> {
        // The entry keeps the unit, so no other unit gets its address.
        let unit = unit?;
        let functions = (self.functions)
            .entry(Arc::as_ptr(&unit) as usize)
            .or_insert_with(|| Arc::new(Functions::new(unit)));
        Ok(Arc::clone(functions))
    }

    fn our_owners(&mut self, comparison: &Comparison<'_>) -> Result<Owners, String> {
        if let Some(owners) = &self.our_owners {
            return Ok(Arc::clone(owners));
        }
        let owners = owners(&comparison.file.verifying_sources, |path| {
            self.functions(comparison.our_unit(path))
        })?;
        self.our_owners = Some(Arc::clone(&owners));
        Ok(owners)
    }

    fn their_owners(
        &mut self,
        comparison: &Comparison<'_>,
        origin: &ContractOrigin,
        logical: &str,
    ) -> Result<Owners, String> {
        let key = (origin.module.clone(), logical.to_owned());
        if let Some(owners) = self.their_owners.get(&key) {
            return Ok(Arc::clone(owners));
        }
        let owners = owners(&origin.sources, |path| {
            self.functions(comparison.their_unit(path, logical))
        })?;
        self.their_owners.insert(key, Arc::clone(&owners));
        Ok(owners)
    }

    /// Shows that `name` in this sidecar's `source` is the definition that
    /// `origin` proved its contract for: the same body, reaching the same
    /// functions, with every declaration a body or contract could name the
    /// same.
    pub(super) fn same_definition(
        &mut self,
        comparison: &Comparison<'_>,
        block: &FunctionBlock,
        origin: &ContractOrigin,
        source: &str,
        name: &str,
    ) -> Result<(), String> {
        if comparison.ours.has_captures()
            && let UnitSelection::Program(_) = comparison.captured(origin)?
        {
            return Err("Click does not compare definitions in two languages".into());
        }
        let selected = (block.signature().c_source.as_deref())
            .map(|path| project_relative_source(&origin.module, path));
        let mut proved_in = Vec::new();
        for path in &origin.sources {
            if selected.as_ref().is_none_or(|selected| selected == path)
                && (self
                    .functions(comparison.their_unit(path, source))?
                    .by_source_name)
                    .contains_key(name)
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

        // Each function reached, with the pair of files that reached it: a
        // name local to its file means that file's function.
        let here = self.functions(comparison.our_unit(source))?;
        let mut pending = (here.by_source_name.get(name).into_iter().flatten())
            .map(|position| here.unit.functions[*position].name().to_owned())
            .collect::<Vec<_>>();
        let files = (origin.module.clone(), source.to_owned(), proved_in.clone());
        if !self.files.contains(&files) {
            separate_static_objects(comparison, origin, source, proved_in)?;
            // A body can call a function through an object that both files
            // initialize with its address.
            let there = comparison.their_unit(proved_in, source)?;
            pending.extend(
                initializer_functions(&here.unit)
                    .intersection(&initializer_functions(&there))
                    .cloned(),
            );
            self.files.insert(files);
        }
        let mut pending = (pending.into_iter())
            .map(|key| (key, source.to_owned(), proved_in.clone()))
            .collect::<Vec<_>>();
        while let Some((key, ours, theirs)) = pending.pop() {
            record_step();
            let local = is_local(&key);
            let shown = (
                origin.module.clone(),
                key,
                local.then(|| (ours.clone(), theirs.clone())),
            );
            if self.same.contains(&shown) {
                continue;
            }
            let key = &shown.1;
            let ours = match local {
                true => Some(ours),
                false => self.our_owners(comparison)?.get(key).cloned(),
            };
            let left = match &ours {
                Some(path) => Some(self.functions(comparison.our_unit(path))?),
                None => None,
            };
            let logical = ours.as_deref().unwrap_or(source);
            let theirs = match local {
                true => Some(theirs),
                false => self
                    .their_owners(comparison, origin, logical)?
                    .get(key)
                    .cloned(),
            };
            let right = match &theirs {
                Some(path) => Some(self.functions(comparison.their_unit(path, logical))?),
                None => None,
            };
            let left = left.as_ref().and_then(|functions| functions.get(key));
            let right = right.as_ref().and_then(|functions| functions.get(key));
            match (left, right) {
                (Some(left), Some(right)) if left.same_c_definition(right) => {
                    let (Some(ours), Some(theirs)) = (ours, theirs) else {
                        unreachable!("both definitions were found in a file")
                    };
                    pending.extend(
                        c_statement_calls(left)
                            .into_iter()
                            .map(|key| (key, ours.clone(), theirs.clone())),
                    );
                }
                // The linker gives one external symbol one definition.
                (None, None) if !local => {}
                (Some(_), None) | (None, Some(_)) if !local && key != name => {}
                _ => {
                    let key = crate::languages::c::function_names::source_spelling(key);
                    return Err(format!(
                        "Click cannot show that `{proved_in}` defines `{key}` the same way"
                    ));
                }
            }
            self.same.insert(shown);
        }
        Ok(())
    }
}

/// `source` has its own copy of each `static` object `proved_in` has. No other
/// file may know the object by the same name, since a function there would
/// change one copy and not the other.
fn separate_static_objects(
    comparison: &Comparison<'_>,
    origin: &ContractOrigin,
    source: &str,
    proved_in: &str,
) -> Result<(), String> {
    let entry = comparison.file.entry_module.as_deref().unwrap_or_default();
    let here = comparison.our_unit(source)?;
    let there = comparison.their_unit(proved_in, source)?;
    for ours in &comparison.file.verifying_sources {
        let same_as = project_relative_source(entry, ours);
        for theirs in &origin.sources {
            let copies = if ours == source && theirs == proved_in {
                None
            } else if same_as != *theirs {
                let left = comparison.our_unit(ours)?;
                let right = comparison.their_unit(theirs, ours)?;
                shared_static_object(&left, &right)
                    .map(|name| (theirs.as_str(), ours.as_str(), name))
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
