//! Which C definitions an imported contract applies to. The sidecar that
//! declares a contract proved it for a definition in the sources it verifies.
//! Another definition of the same name can do something else.

mod c_definitions;
mod programs;

use super::*;
use crate::languages::PreparedProgram;
use crate::languages::c::compiler_import::PreparedCImport;
use crate::languages::interface::ImportedFunction;
use crate::project::UnitSelection;
use crate::surface::modules::{ContractOrigin, project_relative_source};

/// The source text's address, its path, and the path it is parsed as.
pub(super) type UnitKey = (Option<usize>, String, String);

/// Counts one step of comparing an imported sidecar's sources with this one's.
fn record_step() {
    crate::instrumentation::record_deterministic_work(1);
    #[cfg(test)]
    COMPARISON_WORK.set(COMPARISON_WORK.get() + 1);
}

#[cfg(test)]
thread_local! {
    static COMPARISON_WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Refuses an imported contract, or an `extern` one this sidecar writes, that
/// would be used for a definition it was not proved for.
pub(super) fn check(
    file: &ClickFile,
    c_sources: &ProgramSourceContext<'_>,
    functions: &BTreeMap<String, (String, ImportedFunction)>,
) -> Result<(), ClickError> {
    if file.imported_sidecars.is_empty()
        && !(file.function_blocks().iter()).any(FunctionBlock::is_external)
    {
        return Ok(());
    }
    let comparison = Comparison::new(file, c_sources);
    check_declarations(&comparison)?;
    let mut programs = programs::Compared::default();
    let mut definitions = c_definitions::Compared::default();
    let mut blocks = BTreeMap::<&str, Vec<&FunctionBlock>>::new();
    for block in file.function_blocks() {
        blocks
            .entry(block.signature().name())
            .or_default()
            .push(block);
    }
    for (source, function) in functions.values() {
        // A C++ or Rust source also lists the functions it only declares.
        let declared_only = matches!(c_sources.source, ProgramSource::Program { .. })
            && function.prelowered_kernel_function().is_none();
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
            if declared_only {
                continue;
            }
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
        let same = if let ProgramSource::Program { import, execution } = &c_sources.source {
            comparison.captured(origin).and_then(|theirs| match theirs {
                UnitSelection::Program(theirs) => {
                    programs.same_function(import, execution, &origin.module, theirs, function)
                }
                UnitSelection::C(_) => {
                    Err("Click does not compare definitions in two languages".into())
                }
            })
        } else {
            definitions.same_definition(&comparison, block, origin, source, name)
        };
        if let Err(reason) = same {
            let name = crate::languages::display_source_names(name);
            return Err(ClickError::new(format!(
                "the contract of `{name}` imported from `{}` was not proved for the definition in `{source}`: {reason}; define `{name}` once in a file both sources include, or import a sidecar without this contract",
                origin.module
            ))
            .with_proof_refusal(ProofRefusal::Contract));
        }
    }
    Ok(())
}

/// The C sources of this sidecar, or of the sidecars it imports, by path:
/// their text with local headers, or the captures of project units.
struct CInputs<'a> {
    text: BTreeMap<&'a str, &'a str>,
    captures: BTreeMap<String, &'a PreparedCImport>,
}

impl CInputs<'_> {
    fn has_captures(&self) -> bool {
        !self.captures.is_empty()
    }
}

/// What the sources of the importing and the imported sidecars are compared
/// from.
struct Comparison<'a> {
    file: &'a ClickFile,
    c_sources: &'a ProgramSourceContext<'a>,
    ours: CInputs<'a>,
    theirs: CInputs<'a>,
}

impl<'a> Comparison<'a> {
    fn new(file: &'a ClickFile, c_sources: &'a ProgramSourceContext<'a>) -> Self {
        let ours = match &c_sources.source {
            ProgramSource::Bundle(bundle) => CInputs {
                text: bundle.clone(),
                captures: BTreeMap::new(),
            },
            ProgramSource::PreparedC { imports, .. } => CInputs {
                text: BTreeMap::new(),
                captures: (imports.iter())
                    .map(|import| (import.logical_source().to_owned(), import))
                    .collect(),
            },
            ProgramSource::Program { .. } => CInputs {
                text: BTreeMap::new(),
                captures: BTreeMap::new(),
            },
        };
        let mut captures = BTreeMap::new();
        for origin in &file.imported_sidecars {
            if let Some(Ok(UnitSelection::C(imports))) =
                c_sources.imported_captures.get(&origin.module)
            {
                for import in imports {
                    let path = project_relative_source(&origin.module, import.logical_source());
                    captures.insert(path, import);
                }
            }
        }
        let theirs = CInputs {
            text: (c_sources.imported_c_sources.iter())
                .map(|(path, source)| (path.as_str(), source.as_str()))
                .collect(),
            captures,
        };
        Self {
            file,
            c_sources,
            ours,
            theirs,
        }
    }

    /// Whether this sidecar and `origin` verify the same sources, or one
    /// verifies all the other's.
    fn shares_sources(&self, origin: &ContractOrigin) -> bool {
        origin.shared.len() == origin.sources.len()
            || origin.shared.len() == self.file.verifying_sources.len()
    }

    /// The captures of `origin`'s sources, when this sidecar's are captured.
    fn captured(&self, origin: &ContractOrigin) -> Result<&'a UnitSelection, String> {
        match self.c_sources.imported_captures.get(&origin.module) {
            Some(Ok(selection)) => Ok(selection),
            Some(Err(error)) => Err(format!("its sources have no current capture: {error}")),
            None => Err("no project unit captures its sources".into()),
        }
    }

    fn our_unit(&self, path: &str) -> Result<Arc<syntax::CTranslationUnit>, String> {
        self.unit(&self.ours, path, path)
    }

    /// Parses an imported sidecar's `path` as this sidecar's file `ours`, so
    /// that declarations local to either file have the same identities and
    /// equality decides.
    fn their_unit(&self, path: &str, ours: &str) -> Result<Arc<syntax::CTranslationUnit>, String> {
        self.unit(&self.theirs, path, ours)
    }

    fn unit(
        &self,
        inputs: &CInputs<'_>,
        path: &str,
        logical_path: &str,
    ) -> Result<Arc<syntax::CTranslationUnit>, String> {
        let capture = inputs.captures.get(path);
        let address = match capture {
            Some(import) => Some(import.source().as_ptr() as usize),
            None => inputs.text.get(path).map(|text| text.as_ptr() as usize),
        };
        // The importing sidecar's file and an imported one can share a path.
        let key = (address, path.to_owned(), logical_path.to_owned());
        let units = &self.c_sources.comparable_units;
        if let Some(unit) = units.borrow().get(&key) {
            return Ok(Arc::clone(unit));
        }
        let interfaces = &self.c_sources.interface_candidates;
        let variadic_types = crate::surface::validation::variadic_types;
        let unit = match capture {
            Some(import) => syntax::parse_import_for_comparison(
                import,
                logical_path,
                interfaces,
                variadic_types,
            ),
            None => {
                let target = self.file.selected_c_target();
                let expanded = crate::languages::c::source::expand_includes_for_target(
                    path,
                    &inputs.text,
                    target,
                )
                .map_err(|error| error.to_string())?;
                syntax::parse_translation_unit_for_comparison(
                    expanded.source(),
                    logical_path,
                    expanded.line_map(),
                    target,
                    interfaces,
                    variadic_types,
                )
            }
        }
        .map(Arc::new)
        .map_err(|error| format!("`{path}` does not parse: {error}"))?;
        units.borrow_mut().insert(key, Arc::clone(&unit));
        Ok(unit)
    }
}

/// Refuses an imported sidecar whose sources declare a type or object
/// differently from this sidecar's. Its theorems, definitions and contracts
/// were proved with its own declarations and are read here with these.
fn check_declarations(comparison: &Comparison<'_>) -> Result<(), ClickError> {
    let Comparison {
        file, c_sources, ..
    } = comparison;
    if file.verifying_sources.is_empty() {
        return Ok(());
    }
    // Two project files can give their units different compiler options.
    let project = |module: &str| c_sources.unit_projects.get(module);
    let entry = file.entry_module().unwrap_or_default();
    for origin in &file.imported_sidecars {
        // Captures record what those options did. Without them, or for a source
        // both sidecars verify, only the project file tells the builds apart.
        let captured = !matches!(c_sources.source, ProgramSource::Bundle(_))
            && origin.shared.is_empty()
            && comparison.captured(origin).is_ok();
        if !captured && project(&origin.module) != project(entry) {
            return Err(ClickError::new(format!(
                "`{}` cannot be imported here: its sources are not compiled by the same `click.project.json` as this sidecar's, so its declarations can have another meaning",
                origin.module
            ))
            .with_proof_refusal(ProofRefusal::Contract));
        }
        if comparison.shares_sources(origin) {
            continue;
        }
        declares_alike(comparison, origin).map_err(|reason| {
            ClickError::new(format!(
                "`{}` cannot be imported here: {reason}; what it proves holds of its own declarations",
                origin.module
            ))
            .with_proof_refusal(ProofRefusal::Contract)
        })?;
    }
    Ok(())
}

fn declares_alike(comparison: &Comparison<'_>, origin: &ContractOrigin) -> Result<(), String> {
    let theirs = match &comparison.c_sources.source {
        ProgramSource::Bundle(_) => None,
        _ => Some(comparison.captured(origin)?),
    };
    if let ProgramSource::Program { import, execution } = &comparison.c_sources.source {
        return match theirs {
            Some(UnitSelection::Program(program)) => {
                programs::declare_alike(import, execution, program)
            }
            _ => mixed_languages(
                import,
                execution,
                |path| comparison.their_unit(path, path),
                origin,
            ),
        };
    }
    if let Some(UnitSelection::Program(program)) = theirs {
        let execution = program.prepare_execution()?;
        for ours in &comparison.file.verifying_sources {
            let unit = comparison.our_unit(ours)?;
            no_shared_record(program, &execution, &unit)?;
        }
        return Ok(());
    }
    let entry = comparison.file.entry_module().unwrap_or_default();
    for ours in &comparison.file.verifying_sources {
        let left = comparison.our_unit(ours)?;
        for theirs in &origin.sources {
            if origin.shared.contains(ours) && project_relative_source(entry, ours) == *theirs {
                continue;
            }
            let right = comparison.their_unit(theirs, ours)?;
            if let Some(name) = differing_declaration(&left, &right) {
                return Err(format!(
                    "`{theirs}` and `{ours}` declare `{name}` differently"
                ));
            }
        }
    }
    Ok(())
}

fn mixed_languages(
    program: &PreparedProgram,
    execution: &crate::languages::PreparedExecution,
    unit: impl Fn(&str) -> Result<Arc<syntax::CTranslationUnit>, String>,
    origin: &ContractOrigin,
) -> Result<(), String> {
    (origin.sources.iter())
        .try_for_each(|path| no_shared_record(program, execution, unit(path)?.as_ref()))
}

/// Refuses a record that a C++ program and a C file both declare. Their
/// layouts are recorded in different forms. A Rust record's name holds its
/// crate, so no C record has it.
fn no_shared_record(
    program: &PreparedProgram,
    execution: &crate::languages::PreparedExecution,
    unit: &syntax::CTranslationUnit,
) -> Result<(), String> {
    if program.language() == crate::languages::SourceLanguage::Rust {
        return Ok(());
    }
    match (unit.structs.keys())
        .chain(unit.unions.keys())
        .chain(unit.head_typedefs.keys())
        .find(|name| execution.layouts.contains_key(*name))
    {
        Some(name) => Err(format!("C and C++ sources both declare `{name}`")),
        None => Ok(()),
    }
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

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/verification/imported_contracts.rs");
}
