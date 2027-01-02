//! Load projects, sidecars and markdown fixtures as verifier inputs.
//! Command dispatch and rendering live in the CLI.
use crate::languages::PreparedProgram;
use crate::languages::c::compiler_import::PreparedCImport;
use crate::languages::c::source as c_source;
pub use crate::source::{containing_directory, write_file_atomically};
use crate::surface::verifying_source_paths;
use crate::surface::{CProjectProfile, ClickModuleSource, ClickProject, SourceContainer};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Reads the C sources a sidecar declares with `verifying`, relative to the
/// sidecar's directory.
pub fn read_declared_sources(
    click_path: &Path,
    click_source: &str,
) -> Result<Vec<(String, String)>, String> {
    let parent = containing_directory(click_path);
    verifying_source_paths(click_source)
        .map_err(|error| error.report())?
        .into_iter()
        .map(|name| {
            let source = fs::read_to_string(parent.join(&name))
                .map_err(|error| format!("failed to read `{name}`: {error}"))?;
            Ok((name, source))
        })
        .collect()
}

/// Reads the C sources a sidecar declares with `verifying`, plus all
/// recursively included project-local headers, relative to the sidecar's
/// directory.
pub fn read_verifying_sources(
    click_path: &Path,
    click_source: &str,
) -> Result<Vec<(String, String)>, String> {
    // Header discovery preprocesses the sources, so it needs the sidecar's
    // selected C implementation target before any proof runs.
    let target = crate::surface::selected_c_target(click_source).map_err(|error| error.report())?;
    read_verifying_sources_for_target(click_path, click_source, target)
}

pub fn read_verifying_sources_for_target(
    click_path: &Path,
    click_source: &str,
    target: crate::languages::c::target::CTarget,
) -> Result<Vec<(String, String)>, String> {
    let parent = containing_directory(click_path);
    let declared = read_declared_sources(click_path, click_source)?;
    // Read all declarations first so a missing source precedes include errors.
    let roots = declared.iter().map(|(name, _)| name.clone()).collect();
    // Match the first occurrence if a source is declared twice.
    let mut declared = declared.into_iter().rev().collect::<BTreeMap<_, _>>();
    load_c_source_bundle(
        roots,
        target,
        |name| match declared.remove(name) {
            Some(source) => Ok(source),
            None => fs::read_to_string(parent.join(name))
                .map_err(|error| format!("failed to read `{name}`: {error}")),
        },
        |name| parent.join(name).is_symlink(),
        |error| format!("failed to process C source includes: {error}"),
    )
}

/// Load declared sources before their local headers, in discovery order.
/// The reader determines how to report a missing working tree or Git file.
pub fn load_c_source_bundle<E>(
    roots: Vec<String>,
    target: crate::languages::c::target::CTarget,
    mut read: impl FnMut(&str) -> Result<String, E>,
    is_symlink: impl Fn(&str) -> bool,
    include_error: impl Fn(c_source::CSourceError) -> E,
) -> Result<Vec<(String, String)>, E> {
    let mut loaded = Vec::new();
    walk_c_sources(roots, IncludeOrder::BreadthFirst, |name| {
        let source = read(&name)?;
        let includes =
            c_source::local_include_paths_for_target(&name, &source, target, &is_symlink)
                .map_err(&include_error)?;
        loaded.push((name, source));
        Ok::<_, E>(includes)
    })?;
    Ok(loaded)
}

pub(crate) enum IncludeOrder {
    BreadthFirst,
    DepthFirst,
}

/// Both source loading and per-root change tracking visit each path once.
/// Preserve the order in which each reports errors in nested headers.
pub(crate) fn walk_c_sources<E>(
    roots: Vec<String>,
    order: IncludeOrder,
    mut visit: impl FnMut(String) -> Result<Vec<String>, E>,
) -> Result<(), E> {
    let mut pending = std::collections::VecDeque::from(roots);
    let mut seen = std::collections::BTreeSet::new();
    while let Some(name) = match order {
        IncludeOrder::BreadthFirst => pending.pop_front(),
        IncludeOrder::DepthFirst => pending.pop_back(),
    } {
        if seen.insert(name.clone()) {
            pending.extend(visit(name)?);
        }
    }
    Ok(())
}

/// Inputs selected by a sidecar. An explicit import manifest is authoritative;
/// malformed or missing locked artifacts are errors rather than a legacy
/// source-bundle fallback.
#[derive(Clone)]
pub enum VerificationInput {
    Bundle(Vec<(String, String)>),
    Prepared(Vec<PreparedCImport>),
    PreparedProgram(PreparedProgram),
}

impl VerificationInput {
    pub fn is_prepared(&self) -> bool {
        matches!(self, Self::Prepared(_) | Self::PreparedProgram(_))
    }

    /// These inputs as the verifier's entry points take them.
    pub fn program_inputs(&self) -> crate::surface::ProgramInputs<'_> {
        match self {
            Self::Bundle(sources) => crate::surface::ProgramInputs::Bundle(source_refs(sources)),
            Self::Prepared(imports) => crate::surface::ProgramInputs::Prepared(imports),
            Self::PreparedProgram(import) => crate::surface::ProgramInputs::program(import),
        }
    }
}

pub fn read_verification_inputs(
    sidecar: &Path,
    click_source: &str,
) -> Result<VerificationInput, String> {
    read_lone_sidecar_inputs(sidecar, click_source).map(|(_, inputs)| inputs)
}

/// Loads a lone sidecar's Click project and its C inputs. The C target comes
/// from the whole project, imported modules and project config included,
/// exactly as `click verify` selects it.
pub fn read_lone_sidecar_inputs(
    sidecar: &Path,
    click_source: &str,
) -> Result<(ClickProject, VerificationInput), String> {
    let project = read_click_project(sidecar, click_source)?;
    let inputs = read_verification_inputs_for_project(sidecar, click_source, &project)?;
    Ok((project, inputs))
}

pub fn read_verification_inputs_for_project(
    sidecar: &Path,
    click_source: &str,
    project: &ClickProject,
) -> Result<VerificationInput, String> {
    let target =
        crate::surface::selected_project_c_target(project).map_err(|error| error.report())?;
    read_verification_inputs_with_c_target(sidecar, click_source, target, false, project)
}

fn read_verification_inputs_with_c_target(
    sidecar: &Path,
    click_source: &str,
    target: crate::languages::c::target::CTarget,
    refresh: bool,
    sidecar_project: &ClickProject,
) -> Result<VerificationInput, String> {
    refuse_per_sidecar_config(sidecar)?;
    let unit_selection = project_unit_selection(sidecar, click_source)?;
    if let Some((mut project, requested)) = unit_selection {
        project.set_interfaces(sidecar_project.interface_candidates());
        project.set_rust_loans(
            sidecar_project
                .rust_loan_declarations()
                .map_err(|e| e.report())?,
        );
        let inputs = if refresh {
            project.prepared_sources_with_refresh(&requested)
        } else {
            project.prepared_sources(&requested)
        }?;
        return Ok(
            match inputs.expect("the project lists the selected sources") {
                crate::project::UnitSelection::C(imports) => VerificationInput::Prepared(imports),
                crate::project::UnitSelection::Program(program) => {
                    VerificationInput::PreparedProgram(program)
                }
            },
        );
    }
    // Named before its includes are read, whose errors would hide the cause.
    for path in verifying_source_paths(click_source).map_err(|error| error.report())? {
        crate::languages::check_not_cpp_name(&path)?;
    }
    Ok(VerificationInput::Bundle(
        read_verifying_sources_for_target(sidecar, click_source, target)?,
    ))
}

fn refuse_per_sidecar_config(sidecar: &Path) -> Result<(), String> {
    let name = sidecar
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| format!("sidecar path `{}` has no valid filename", sidecar.display()))?;
    let config = sidecar.with_file_name(format!("{name}.import.json"));
    match fs::symlink_metadata(&config) {
        Ok(_) => Err(per_sidecar_config_refusal(&config)),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("failed to inspect `{}`: {error}", config.display())),
    }
}

/// The refusal of a per-sidecar `<sidecar>.import.json`, naming its
/// replacement.
pub fn per_sidecar_config_refusal(config: &Path) -> String {
    format!(
        "`{}` is a per-sidecar import config, which Click no longer reads; declare its sources as a unit of a `{}` at the project root, remove the config and its lock, and run `click capture` (see docs/reference/cli/capture.md#project-units)",
        config.display(),
        crate::project::FILE_NAME
    )
}

/// Captures the configured compilations selected by a sidecar.
pub fn capture_sidecar(sidecar: &Path) -> Result<(), String> {
    let (project, paths) = capture_selection(sidecar)?;
    project.capture_sources(&paths)
}

/// Entry point exclusively for the separate cargo-click build tool.
pub fn cargo_capture_sidecar(sidecar: &Path) -> Result<(), String> {
    let (project, paths) = capture_selection(sidecar)?;
    project.capture_manifest(&paths)
}

fn capture_selection(sidecar: &Path) -> Result<(crate::project::Project, Vec<PathBuf>), String> {
    let source = fs::read_to_string(sidecar)
        .map_err(|error| format!("read `{}`: {error}", sidecar.display()))?;
    refuse_per_sidecar_config(sidecar)?;
    let (project, requested) = project_unit_selection(sidecar, &source)?.ok_or_else(|| {
        format!(
            "`{}` selects no configured compiler sources",
            sidecar.display()
        )
    })?;
    let paths = requested
        .into_iter()
        .map(|(name, path)| {
            path.ok_or_else(|| {
                format!(
                    "cannot resolve source `{name}` from `{}`",
                    sidecar.display()
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut project = project;
    let sidecar_project = read_click_project(sidecar, &source)?;
    project.set_interfaces(sidecar_project.interface_candidates());
    project.set_rust_loans(
        sidecar_project
            .rust_loan_declarations()
            .map_err(|e| e.report())?,
    );
    Ok((project, paths))
}

/// The project whose units list a sidecar's `verifying` sources, found as the
/// nearest `click.project.json` above it, with the sidecar's requested
/// sources.
#[allow(clippy::type_complexity)]
fn project_unit_selection(
    sidecar: &Path,
    click_source: &str,
) -> Result<Option<(crate::project::Project, Vec<(String, Option<PathBuf>)>)>, String> {
    let directory = containing_directory(sidecar);
    let Some(project) = crate::project::Project::find(directory)? else {
        return Ok(None);
    };
    if !project.has_units() {
        return Ok(None);
    }
    let requested = verifying_source_paths(click_source)
        .map_err(|error| error.report())?
        .into_iter()
        .map(|name| {
            let path = fs::canonicalize(directory.join(&name)).ok();
            (name, path)
        })
        .collect::<Vec<_>>();
    if !project.lists_any(&requested) {
        return Ok(None);
    }
    Ok(Some((project, requested)))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProjectConfigJson {
    target: Option<String>,
    mode: Option<String>,
    runtime: Option<String>,
    resource_semantics: Option<String>,
    /// The optimization level and the units are read by
    /// [`crate::project::Project`].
    #[allow(dead_code)]
    optimization: Option<String>,
    #[allow(dead_code)]
    units: Option<serde_json::Value>,
}

fn read_c_project_profile(
    directory: &Path,
    boundary_root: &Path,
) -> Result<Option<CProjectProfile>, String> {
    let path = directory.join("click.project.json");
    match fs::symlink_metadata(&path) {
        Ok(_) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(format!("failed to inspect `{}`: {error}", path.display())),
    }
    let resolved = fs::canonicalize(&path)
        .map_err(|error| format!("failed to resolve `{}`: {error}", path.display()))?;
    if !resolved.starts_with(boundary_root) {
        return Err(format!(
            "Click project config `{}` escapes project root `{}`",
            path.display(),
            boundary_root.display()
        ));
    }
    let source = fs::read_to_string(&resolved)
        .map_err(|error| format!("failed to read `{}`: {error}", path.display()))?;
    let config: ProjectConfigJson = serde_json::from_str(&source)
        .map_err(|error| format!("invalid Click project config `{}`: {error}", path.display()))?;
    let target = if config.target.is_none() && config.mode.is_none() {
        None
    } else {
        Some(
            crate::languages::c::target::CTarget::from_parts(
                config.target.as_deref(),
                config.mode.as_deref(),
            )
            .map_err(|error| format!("{error} in `{}`", path.display()))?,
        )
    };
    let runtime = config
        .runtime
        .map(|name| {
            crate::languages::c::thread_runtime::CThreadRuntime::from_name(&name)
                .ok_or_else(|| format!("unknown C runtime `{name}` in `{}`", path.display()))
        })
        .transpose()?;
    if config.resource_semantics.is_some() {
        return Err(retired_resource_semantics_setting(
            &path.display().to_string(),
        ));
    }
    Ok(Some(CProjectProfile { target, runtime }))
}

/// The diagnostic for the retired migration setting, in a project config or
/// on an mdtest's ```click fence.
fn retired_resource_semantics_setting(location: &str) -> String {
    format!(
        "`{location}` selects `resource_semantics`, a retired migration setting; authority semantics are now the only resource semantics, so remove it"
    )
}

/// Loads the entry sidecar and its transitive local Click imports once, within
/// the sidecar's project root ([`sidecar_project_root`]).
pub fn read_click_project(sidecar: &Path, click_source: &str) -> Result<ClickProject, String> {
    read_click_project_at_root(sidecar, click_source, &sidecar_project_root(sidecar)?)
}

/// Loads an entry sidecar and its transitive local Click imports within an
/// explicit project root.
///
/// The root is a Click concern, not a version-control concern. Canonical paths
/// enforce the boundary and deduplicate diamonds; project-relative identities
/// keep diagnostics and artifacts deterministic across worktree locations.
pub fn read_click_project_at_root(
    sidecar: &Path,
    click_source: &str,
    project_root: &Path,
) -> Result<ClickProject, String> {
    read_click_project_at_root_with_offset(sidecar, click_source, project_root, 0)
}

fn read_click_project_at_root_with_offset(
    sidecar: &Path,
    click_source: &str,
    project_root: &Path,
    line_offset: usize,
) -> Result<ClickProject, String> {
    let entry = fs::canonicalize(sidecar)
        .map_err(|error| format!("failed to resolve `{}`: {error}", sidecar.display()))?;
    let root = fs::canonicalize(project_root).map_err(|error| {
        format!(
            "failed to resolve Click project root `{}`: {error}",
            project_root.display()
        )
    })?;
    if !entry.starts_with(&root) {
        return Err(format!(
            "Click entry `{}` is outside project root `{}`",
            entry.display(),
            root.display()
        ));
    }
    let mut sources = BTreeMap::<PathBuf, String>::new();
    sources.insert(entry.clone(), click_source.to_string());
    let mut resolved_imports = BTreeMap::<PathBuf, Vec<PathBuf>>::new();
    let mut state = BTreeMap::<PathBuf, u8>::new();
    let mut stack = Vec::new();
    load_click_module(
        &entry,
        &root,
        &mut sources,
        &mut resolved_imports,
        &mut state,
        &mut stack,
        line_offset,
    )?;
    let identity = |path: &Path| -> Result<String, String> {
        path.strip_prefix(&root)
            .map(|relative| relative.to_string_lossy().replace('\\', "/"))
            .map_err(|_| {
                format!(
                    "Click module `{}` is outside project root `{}`",
                    path.display(),
                    root.display()
                )
            })
    };
    let mut modules = Vec::with_capacity(sources.len());
    for (path, source) in &sources {
        let imports = resolved_imports
            .get(path)
            .into_iter()
            .flatten()
            .map(|imported| identity(imported))
            .collect::<Result<Vec<_>, _>>()?;
        modules.push(ClickModuleSource::new(
            identity(path)?,
            source.clone(),
            imports,
        ));
    }
    modules.sort_by(|left, right| left.identity().cmp(right.identity()));
    let project = ClickProject::new(identity(&entry)?, modules);
    // The project file is the nearest one at or above the sidecar: the
    // sidecar's project root.
    let project = with_c_project_profile(project, &entry)?;
    check_imported_targets(&root, &project)?;
    let projects = (project.modules().iter())
        .filter_map(|module| {
            let identity = module.identity();
            let file = match project_unit_selection(&root.join(identity), module.source()) {
                Ok(None) => return None,
                Ok(Some((project, _))) => project.root().to_string_lossy().into_owned(),
                // An unreadable project file is no other module's.
                Err(error) => format!("{identity}: {error}"),
            };
            Some((identity.to_owned(), file))
        })
        .collect::<BTreeMap<_, _>>();
    let sources = read_imported_c_sources(&root, &project, &projects);
    let captures = load_imported_captures(&root, &project, &projects);
    Ok(project
        .with_imported_c_sources(sources)
        .with_unit_projects(projects)
        .with_imported_captures(captures))
}

/// Loads the captures of the sources each imported module verifies in units
/// of the entry's project file. An imported module of another project file is
/// refused without them, and one that verifies the entry's sources needs none.
fn load_imported_captures(
    root: &Path,
    project: &ClickProject,
    unit_projects: &BTreeMap<String, String>,
) -> Vec<(String, Result<crate::project::UnitSelection, String>)> {
    let Some(ours) = unit_projects.get(project.entry()) else {
        return Vec::new();
    };
    let interfaces = project.interface_candidates();
    let loans = project.rust_loan_declarations().map_err(|e| e.report());
    let select = |module: &ClickModuleSource| {
        project_unit_selection(&root.join(module.identity()), module.source())
    };
    let paths = |requested: &[(String, Option<PathBuf>)]| {
        (requested.iter())
            .map(|(_, path)| path.clone())
            .collect::<std::collections::BTreeSet<_>>()
    };
    let entry = (project.modules().iter())
        .find(|module| module.identity() == project.entry())
        .and_then(|module| select(module).ok().flatten())
        .map(|(_, requested)| paths(&requested));
    let mut captures = Vec::new();
    for module in project.modules() {
        if module.identity() == project.entry()
            || unit_projects.get(module.identity()) != Some(ours)
        {
            continue;
        }
        let capture = select(module).and_then(|selection| {
            let Some((mut units, requested)) = selection else {
                return Ok(None);
            };
            if Some(paths(&requested)) == entry {
                return Ok(None);
            }
            units.set_interfaces(interfaces.clone());
            units.set_rust_loans(loans.clone()?);
            units.prepared_sources(&requested)
        });
        if let Some(capture) = capture.transpose() {
            captures.push((module.identity().to_owned(), capture));
        }
    }
    captures
}

fn with_c_project_profile(project: ClickProject, sidecar: &Path) -> Result<ClickProject, String> {
    let directory = sidecar.parent().expect("a canonical sidecar has a parent");
    Ok(match c_project_profile(directory)? {
        Some(profile) => project.with_c_profile(profile),
        None => project,
    })
}

fn c_project_profile(directory: &Path) -> Result<Option<CProjectProfile>, String> {
    match crate::project::Project::root_of(directory)? {
        Some(project_root) => read_c_project_profile(&project_root, &project_root),
        None => Ok(None),
    }
}

/// Refuses an import that is proved for another target than the entry's. The
/// target decides the sign of `char` and the size of `long`, so the same text
/// states something else there. Each module's text is read once: the modules
/// of one project agree on the target, so a module verified by itself has it
/// when any module it reaches declares it.
fn check_imported_targets(root: &Path, project: &ClickProject) -> Result<(), String> {
    let ours =
        crate::surface::selected_project_c_target(project).map_err(|error| error.report())?;
    let mut declared = std::collections::BTreeSet::new();
    for module in project.modules() {
        let target = (module.declared_c_target()).map_err(|error| error.report())?;
        if target.is_some() {
            declared.insert(module.identity());
        }
    }
    let mut importers = BTreeMap::<&str, Vec<&str>>::new();
    for module in project.modules() {
        for import in module.imports() {
            (importers.entry(import).or_default()).push(module.identity());
        }
    }
    let mut pending = declared.iter().copied().collect::<Vec<_>>();
    while let Some(module) = pending.pop() {
        for importer in importers.get(module).into_iter().flatten() {
            crate::instrumentation::record_deterministic_work(1);
            if declared.insert(importer) {
                pending.push(importer);
            }
        }
    }
    let mut configured = BTreeMap::new();
    for module in project.modules() {
        if module.identity() == project.entry() {
            continue;
        }
        let sidecar = root.join(module.identity());
        let directory = sidecar.parent().expect("a module has a parent");
        let configured = match configured.get(directory) {
            Some(configured) => *configured,
            None => {
                let profile = c_project_profile(directory)?.and_then(|profile| profile.target);
                configured.insert(directory.to_owned(), profile);
                profile
            }
        };
        let theirs = configured.unwrap_or(if declared.contains(module.identity()) {
            ours
        } else {
            crate::languages::c::target::CTarget::SUPPORTED
        });
        if theirs != ours {
            return Err(format!(
                "`{}` is verified for the C target `{}`, so `{}`, which is verified for `{}`, cannot import it",
                module.identity(),
                theirs.name(),
                project.entry(),
                ours.name()
            ));
        }
    }
    Ok(())
}

/// Reads the C sources the imported modules verify, with their local
/// headers. One that cannot be read, or that a project unit compiles with
/// its own flags, is left out: the verifier then refuses a contract that
/// depends on it.
fn read_imported_c_sources(
    root: &Path,
    project: &ClickProject,
    unit_projects: &BTreeMap<String, String>,
) -> Vec<(String, String)> {
    let Ok(target) = crate::surface::selected_project_c_target(project) else {
        return Vec::new();
    };
    let mut roots = std::collections::BTreeSet::new();
    for module in project.modules() {
        if module.identity() == project.entry() || unit_projects.contains_key(module.identity()) {
            continue;
        }
        for source in module.verifying_source_paths().unwrap_or_default() {
            roots.insert(crate::surface::project_relative_source(
                module.identity(),
                source,
            ));
        }
    }
    let read = |name: &str| fs::read_to_string(root.join(name)).map_err(|error| error.to_string());
    roots
        .into_iter()
        .filter_map(|source| {
            let is_symlink = |name: &str| root.join(name).is_symlink();
            load_c_source_bundle(vec![source], target, read, is_symlink, |error| {
                error.to_string()
            })
            .ok()
        })
        .flatten()
        .collect()
}

fn load_click_module(
    path: &Path,
    root: &Path,
    sources: &mut BTreeMap<PathBuf, String>,
    resolved_imports: &mut BTreeMap<PathBuf, Vec<PathBuf>>,
    state: &mut BTreeMap<PathBuf, u8>,
    stack: &mut Vec<PathBuf>,
    line_offset: usize,
) -> Result<(), String> {
    match state.get(path).copied() {
        Some(2) => return Ok(()),
        Some(1) => {
            let start = stack
                .iter()
                .position(|candidate| candidate == path)
                .unwrap_or(0);
            let mut cycle = stack[start..]
                .iter()
                .map(|item| {
                    item.strip_prefix(root)
                        .unwrap_or(item)
                        .display()
                        .to_string()
                })
                .collect::<Vec<_>>();
            cycle.push(
                path.strip_prefix(root)
                    .unwrap_or(path)
                    .display()
                    .to_string(),
            );
            cycle.truncate(13);
            return Err(format!("Click import cycle: {}", cycle.join(" -> ")));
        }
        _ => {}
    }
    if stack.len() >= 256 {
        return Err(format!(
            "Click import chain exceeds 256 modules while loading `{}`",
            path.display()
        ));
    }
    state.insert(path.to_path_buf(), 1);
    stack.push(path.to_path_buf());
    let source = sources
        .get(path)
        .cloned()
        .ok_or_else(|| format!("Click module `{}` was not loaded", path.display()))?;
    let container = SourceContainer::new(
        path.strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/"),
        line_offset,
    );
    let sites = crate::surface::click_import_sites_in_container(&source, Some(&container))
        .map_err(|error| error.concise_report())?;
    let parent = containing_directory(path);
    let mut imports = Vec::with_capacity(sites.len());
    for site in sites {
        let candidate = parent.join(&site.path);
        let imported = fs::canonicalize(&candidate).map_err(|error| {
            format!(
                "{}:{}:{}: failed to resolve import `{}` from `{}`: {error}",
                path.display(),
                site.position.line,
                site.position.column,
                site.path,
                path.display()
            )
        })?;
        if !imported.starts_with(root) {
            return Err(format!(
                "{}:{}:{}: import `{}` resolves outside project root `{}`; a sidecar imports only modules of its own project",
                path.display(),
                site.position.line,
                site.position.column,
                site.path,
                root.display()
            ));
        }
        if imported
            .extension()
            .is_none_or(|extension| extension != "click")
        {
            return Err(format!(
                "{}:{}:{}: import `{}` is not a `.click` module",
                path.display(),
                site.position.line,
                site.position.column,
                site.path
            ));
        }
        if !sources.contains_key(&imported) {
            let imported_source = fs::read_to_string(&imported).map_err(|error| {
                format!(
                    "failed to read imported module `{}`: {error}",
                    imported.display()
                )
            })?;
            sources.insert(imported.clone(), imported_source);
        }
        imports.push(imported.clone());
        load_click_module(&imported, root, sources, resolved_imports, state, stack, 0)?;
    }
    // Keep source order so the resolver can relate every canonical edge back
    // to its exact import declaration. Graph traversal and artifact hashing
    // sort their own copies where order must not affect meaning.
    resolved_imports.insert(path.to_path_buf(), imports);
    stack.pop();
    state.insert(path.to_path_buf(), 2);
    Ok(())
}

pub use crate::source::source_refs;
fn directory_entries(directory: &Path) -> Result<Vec<fs::DirEntry>, String> {
    fs::read_dir(directory)
        .map_err(|error| format!("failed to read `{}`: {error}", directory.display()))?
        .map(|entry| {
            entry.map_err(|error| {
                format!(
                    "failed to read an entry in `{}`: {error}",
                    directory.display()
                )
            })
        })
        .collect()
}

/// One project selected by a CLI target, with its sidecars in order.
///
/// `root` is the project root its sidecars' imports resolve within. `path`
/// is the root, or the selected directory or sidecar when the target names
/// only part of the project.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectedProject {
    pub path: PathBuf,
    pub root: PathBuf,
    pub sidecars: Vec<PathBuf>,
}

/// The Click sidecars a `verify`, `profile`, or `audit` target names, grouped
/// by project.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidecarSelection {
    pub projects: Vec<SelectedProject>,
}

impl SidecarSelection {
    /// Every selected sidecar, in project order.
    pub fn sidecars(&self) -> impl Iterator<Item = &Path> {
        self.projects
            .iter()
            .flat_map(|project| project.sidecars.iter().map(PathBuf::as_path))
    }
}

/// Selects the sidecars behind a target the way `click verify` does.
///
/// A file is one sidecar. A directory selects every sidecar under it, grouped
/// by the project each belongs to ([`sidecar_project_root`]).
pub fn select_sidecars(path: &Path) -> Result<SidecarSelection, String> {
    if !path.is_dir() {
        return Ok(SidecarSelection {
            projects: vec![SelectedProject {
                path: path.to_path_buf(),
                root: sidecar_project_root(path)?,
                sidecars: vec![path.to_path_buf()],
            }],
        });
    }
    let selected = fs::canonicalize(path)
        .map_err(|error| format!("failed to resolve `{}`: {error}", path.display()))?;
    let mut groups = BTreeMap::<PathBuf, Vec<PathBuf>>::new();
    for sidecar in sidecars_under(&selected)? {
        groups
            .entry(sidecar_project_root(&sidecar)?)
            .or_default()
            .push(sidecar);
    }
    let projects = groups
        .into_iter()
        .map(|(root, sidecars)| SelectedProject {
            path: if root.starts_with(&selected) {
                root.clone()
            } else {
                selected.clone()
            },
            root,
            sidecars,
        })
        .collect::<Vec<_>>();
    if projects.is_empty() {
        return Err(format!(
            "`{}` contains no Click sidecars to verify",
            path.display()
        ));
    }
    Ok(SidecarSelection { projects })
}

/// The project root a sidecar's imports resolve within: the nearest
/// directory, from the sidecar's own upward, holding a `click.project.json`.
/// A sidecar with no project file above it is a project of its own, rooted
/// at its directory.
pub fn sidecar_project_root(sidecar: &Path) -> Result<PathBuf, String> {
    let directory = containing_directory(sidecar);
    if let Some(root) = crate::project::Project::root_of(directory)? {
        return Ok(root);
    }
    Ok(fs::canonicalize(directory).unwrap_or_else(|_| directory.to_path_buf()))
}

/// What a `profile` or `audit` target selects: markdown tests, or sidecars
/// chosen exactly as `click verify` chooses them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TargetSelection {
    Mdtests(Vec<PathBuf>),
    Sidecars(SidecarSelection),
}

/// Chooses between mdtest and sidecar mode by shape, not by a flag.
///
/// A `.md` argument names one mdtest. A directory holding real mdtest
/// containers is a mdtest collection even when it also holds local `.click`
/// modules those containers import. Otherwise example projects win, because
/// they carry `README.md` files that must not be mistaken for mdtests; a
/// directory with no sidecar project but some markdown falls back to mdtests.
pub fn select_targets(path: &Path) -> Result<TargetSelection, String> {
    if looks_like_mdtest(path) {
        return find_mdtests(path).map(TargetSelection::Mdtests);
    }
    if !path.is_dir() {
        return select_sidecars(path).map(TargetSelection::Sidecars);
    }
    if directory_contains_mdtests(path)? {
        return find_mdtests(path).map(TargetSelection::Mdtests);
    }
    match select_sidecars(path) {
        Ok(selection) => Ok(TargetSelection::Sidecars(selection)),
        Err(message) => {
            if files_with_extension(path, "md")?.is_empty() {
                Err(message)
            } else {
                find_mdtests(path).map(TargetSelection::Mdtests)
            }
        }
    }
}

/// Returns true when the directory directly contains a recognizable mdtest.
///
/// A malformed container that still has both a Click and an expectation fence
/// counts, so its parse error surfaces instead of the directory silently
/// becoming a Click project merely because it also holds imported modules.
pub fn directory_contains_mdtests(path: &Path) -> Result<bool, String> {
    for markdown in files_with_extension(path, "md")? {
        let source = fs::read_to_string(&markdown)
            .map_err(|error| format!("failed to read `{}`: {error}", markdown.display()))?;
        match parse_mdtest(&markdown, &source) {
            Ok(mdtest) if mdtest.click_source.is_some() && mdtest.expectation.is_some() => {
                return Ok(true);
            }
            Err(_) if source.contains("```click") && source.contains("```expect") => {
                return Ok(true);
            }
            Ok(_) | Err(_) => {}
        }
    }
    Ok(false)
}

/// Reads a sidecar, its transitive local Click imports within
/// `project_root`, and the C inputs its selected target declares.
///
/// `None` uses the sidecar's project root ([`sidecar_project_root`]).
pub fn load_sidecar_inputs(
    click_path: &Path,
    project_root: Option<&Path>,
) -> Result<(String, ClickProject, VerificationInput), String> {
    load_sidecar_inputs_for_verify(click_path, project_root, true)
}

/// Loads inputs for interactive verification, optionally refreshing captures.
pub fn load_sidecar_inputs_for_verify(
    click_path: &Path,
    project_root: Option<&Path>,
    locked: bool,
) -> Result<(String, ClickProject, VerificationInput), String> {
    let click_source = fs::read_to_string(click_path)
        .map_err(|error| format!("failed to read `{}`: {error}", click_path.display()))?;
    let project = match project_root {
        Some(root) => read_click_project_at_root(click_path, &click_source, root)?,
        None => read_click_project(click_path, &click_source)?,
    };
    let target =
        crate::surface::selected_project_c_target(&project).map_err(|error| error.report())?;
    let inputs = read_verification_inputs_with_c_target(
        click_path,
        &click_source,
        target,
        !locked,
        &project,
    )?;
    Ok((click_source, project, inputs))
}

/// One file target of `click verify`, loaded for verification: a sidecar with
/// its imports and declared C inputs, or an mdtest's fenced blocks.
pub struct LoadedTarget {
    pub click_source: String,
    pub project: ClickProject,
    pub inputs: VerificationInput,
    /// The parsed container when the target is an mdtest. Its
    /// `click_start_line` maps lines of the Click block to lines of the file.
    pub mdtest: Option<MdTest>,
}

impl LoadedTarget {
    /// Lines before the Click source inside the target file: zero for a
    /// sidecar, and the lines preceding the ```click block for an mdtest.
    pub fn line_offset(&self) -> usize {
        self.mdtest
            .as_ref()
            .map_or(0, |mdtest| mdtest.click_start_line.saturating_sub(1))
    }
}

/// Loads one file target. A `.md` path is an mdtest whose ```click, ```c, and
/// ```cpp fences are extracted and prepared exactly as the mdtest gate does;
/// its Click imports resolve beside the markdown file. Any other path is a
/// sidecar loaded by [`load_sidecar_inputs`].
pub fn load_target_inputs(
    path: &Path,
    project_root: Option<&Path>,
) -> Result<LoadedTarget, String> {
    if looks_like_mdtest(path) {
        return load_mdtest_target(path, false);
    }
    load_target_inputs_for_verify(path, project_root, true)
}

/// Loads an ordinary verification target with the requested capture policy.
pub fn load_target_inputs_for_verify(
    path: &Path,
    project_root: Option<&Path>,
    locked: bool,
) -> Result<LoadedTarget, String> {
    if looks_like_mdtest(path) {
        return load_mdtest_target(path, locked);
    }
    let (click_source, project, inputs) =
        load_sidecar_inputs_for_verify(path, project_root, locked)?;
    Ok(LoadedTarget {
        click_source,
        project,
        inputs,
        mdtest: None,
    })
}

fn load_mdtest_target(path: &Path, locked: bool) -> Result<LoadedTarget, String> {
    let mdtest = read_mdtest(path)?;
    let click_source = mdtest
        .click_source
        .clone()
        .ok_or_else(|| format!("mdtest `{}` has no ```click block", path.display()))?;
    let inputs = prepare_mdtest_inputs_with_policy(&mdtest, locked)?;
    let project = read_mdtest_click_project(path, &mdtest, &click_source)?;
    Ok(LoadedTarget {
        click_source,
        project,
        inputs,
        mdtest: Some(mdtest),
    })
}

/// Every sidecar under `directory`, recursively and sorted, less the
/// declaration modules ([`crate::surface::click_source_is_declaration_module`]).
/// A module that only declares resources, types, predicates, and pure
/// functions for its importers owns no claim, and it names struct layouts
/// only its importers' `verifying` sources supply, so it is checked where it
/// is imported rather than as an entry of its own. Hidden directories (`.click` artifacts, `.git`) and
/// `target` are skipped, and symbolic links are not followed, except for the
/// files a selected sidecar imports ([`select_skipped_imports`]).
fn sidecars_under(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut sidecars = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(directory) = pending.pop() {
        for entry in directory_entries(&directory)? {
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|error| format!("failed to inspect `{}`: {error}", path.display()))?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if kind.is_dir() {
                if !name.starts_with('.') && name != "target" {
                    pending.push(path);
                }
            } else if kind.is_file()
                && path
                    .extension()
                    .is_some_and(|extension| extension == "click")
            {
                let source = fs::read_to_string(&path)
                    .map_err(|error| format!("failed to read `{}`: {error}", path.display()))?;
                if owns_claims(&path, &source) {
                    sidecars.push(path);
                }
            }
        }
    }
    select_skipped_imports(root, &mut sidecars);
    sidecars.sort();
    Ok(sidecars)
}

/// Whether a `.click` file owns a claim, so that a directory target must
/// verify it: importing the file assumes its claims without checking them.
fn owns_claims(path: &Path, source: &str) -> bool {
    let interface = path
        .file_name()
        .is_some_and(|name| name.to_string_lossy().ends_with(".interface.click"));
    if interface {
        !crate::surface::interface_is_declaration_module(source)
    } else {
        !crate::surface::click_source_is_declaration_module(source)
    }
}

/// Adds each file under `root` that owns a claim and that a selected sidecar
/// imports, directly or not, though the walk skipped where it lives. Each
/// file is read once. A file or import that cannot be read is left for the
/// verification of its importer to report.
fn select_skipped_imports(root: &Path, sidecars: &mut Vec<PathBuf>) {
    let mut seen = sidecars
        .iter()
        .cloned()
        .collect::<std::collections::BTreeSet<_>>();
    let mut pending = sidecars.clone();
    while let Some(importer) = pending.pop() {
        let Ok(source) = fs::read_to_string(&importer) else {
            continue;
        };
        let Ok(sites) = crate::surface::click_import_sites_in_container(&source, None) else {
            continue;
        };
        for site in sites {
            let Ok(imported) = fs::canonicalize(containing_directory(&importer).join(&site.path))
            else {
                continue;
            };
            if !seen.insert(imported.clone()) {
                continue;
            }
            if imported.starts_with(root)
                && fs::read_to_string(&imported).is_ok_and(|source| owns_claims(&imported, &source))
            {
                sidecars.push(imported.clone());
            }
            pending.push(imported);
        }
    }
}

/// Lists the files in `directory` (non-recursively) with the extension.
pub fn files_with_extension(directory: &Path, extension: &str) -> Result<Vec<PathBuf>, String> {
    let mut paths = directory_entries(directory)?
        .into_iter()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|actual| actual == extension))
        .collect::<Vec<_>>();
    paths.sort();
    Ok(paths)
}

/// One markdown test: the C translation units, the Click sidecar, and the
/// expected outcome, all extracted from fenced blocks in a single `.md` file.
///
/// This is single-sourced here so the `mdtests` harness and `click-profile`
/// agree on what an mdtest *is*; a profiler that extracted the sources
/// slightly differently would profile a different program than the gate runs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MdTest {
    /// `(filename, source)` for every ```c block, in file order.
    pub c_sources: Vec<(String, String)>,
    /// The one-based line in the `.md` file of each ```c block's first body
    /// line, parallel to `c_sources`.
    pub c_start_lines: Vec<usize>,
    /// The compiler-imported C++ translation unit, when this is a C++ mdtest.
    pub cpp_source: Option<CppMdTestSource>,
    /// The single ```click block, if the file has one.
    pub click_source: Option<String>,
    /// The one-based line in the `.md` file where the ```click block's first
    /// body line sits, so positions inside the sidecar can be reported as
    /// positions in the markdown file.
    pub click_start_line: usize,
    /// Whether the Click fence marks this fixture as a Quick Solve Test.
    pub quick_solve: bool,
    /// Whether the fixture must verify with proof search disabled.
    pub checked_only: bool,
    /// The ```expect block, if the file has one.
    pub expectation: Option<MdTestExpectation>,
}

/// A deliberately small C++ mdtest profile: one translation unit and its
/// selected functions, imported through the pinned compiler frontend.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CppMdTestSource {
    pub filename: String,
    /// The functions selected for import, several separated by `;` in the
    /// fence: `function=round_trip;pushed_size`.
    pub functions: Vec<String>,
    pub profile: String,
    /// The class templates verified once for every type argument, each
    /// with its type parameters' names, `Cell<T>`.
    pub templates: Vec<String>,
    pub source: String,
    /// Where the fixture's checked-in import lives: the lock and artifact
    /// `click capture` writes, under `cpp-imports/<stem>` beside it.
    pub import_directory: Option<PathBuf>,
}

impl MdTest {
    /// Translates a one-based container line into a one-based line inside the
    /// Click block, rejecting locations outside that block.
    pub fn click_line(&self, container_line: usize) -> Result<usize, String> {
        let click_source = self
            .click_source
            .as_deref()
            .ok_or_else(|| "mdtest has no ```click block".to_string())?;
        let first = self.click_start_line;
        let last = first + click_source.lines().count().saturating_sub(1);
        if container_line < first || container_line > last {
            return Err(format!(
                "line {container_line} is not inside the ```click block (lines {first}..{last})"
            ));
        }
        Ok(container_line - first + 1)
    }

    /// Replaces the Click block body in the original markdown container.
    /// The body is checked against the parsed source before splicing so stale
    /// coordinates cannot silently edit the wrong lines.
    pub fn replace_click_source(
        &self,
        container_source: &str,
        replacement: &str,
    ) -> Result<String, String> {
        let click_source = self
            .click_source
            .as_deref()
            .ok_or_else(|| "mdtest has no ```click block".to_string())?;
        let lines = container_source.lines().collect::<Vec<_>>();
        let body_start = self
            .click_start_line
            .checked_sub(1)
            .ok_or_else(|| "mdtest Click block has an invalid start line".to_string())?;
        let body_len = click_source.lines().count();
        let body_end = body_start
            .checked_add(body_len)
            .filter(|end| *end <= lines.len())
            .ok_or_else(|| "mdtest Click block extends past the container".to_string())?;
        if lines[body_start..body_end] != click_source.lines().collect::<Vec<_>>() {
            return Err("mdtest Click block no longer matches the parsed container".to_string());
        }
        let mut spliced = Vec::with_capacity(lines.len());
        spliced.extend_from_slice(&lines[..body_start]);
        spliced.extend(replacement.lines());
        spliced.extend_from_slice(&lines[body_end..]);
        let mut result = spliced.join("\n");
        if container_source.ends_with('\n') {
            result.push('\n');
        }
        Ok(result)
    }
}

/// What an mdtest expects verification to do.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MdTestExpectation {
    Pass,
    FailContains(String),
}

/// Extracts the fenced blocks of an mdtest.
///
/// `path` only names the file in diagnostics; the content comes from `source`.
pub fn parse_mdtest(path: &Path, source: &str) -> Result<MdTest, String> {
    let mut mdtest = MdTest {
        c_sources: Vec::new(),
        c_start_lines: Vec::new(),
        cpp_source: None,
        click_source: None,
        click_start_line: 1,
        quick_solve: false,
        checked_only: false,
        expectation: None,
    };
    let lines = source.lines().collect::<Vec<_>>();
    let mut index = 0;

    while index < lines.len() {
        let line = lines[index];
        if !line.starts_with("```") {
            index += 1;
            continue;
        }

        let fence_line = index + 1;
        let info = line.trim_start_matches("```").trim();
        index += 1;
        let start_line = index + 1;
        let mut body = Vec::new();
        while index < lines.len() && !lines[index].starts_with("```") {
            body.push(lines[index]);
            index += 1;
        }
        if index == lines.len() {
            return Err(format!(
                "`{}` has unterminated fenced block starting at line {start_line}",
                path.display()
            ));
        }
        index += 1;

        let body = body.join("\n");
        match block_kind(path, fence_line, info)? {
            Some(BlockKind::C { filename }) => {
                if mdtest
                    .c_sources
                    .iter()
                    .any(|(existing, _)| existing == &filename)
                {
                    return Err(format!(
                        "`{}` has duplicate C filename `{filename}` at line {fence_line}",
                        path.display()
                    ));
                }
                mdtest.c_sources.push((filename, body));
                mdtest.c_start_lines.push(start_line);
            }
            Some(BlockKind::Cpp {
                filename,
                functions,
                profile,
                templates,
            }) => {
                if mdtest
                    .cpp_source
                    .replace(CppMdTestSource {
                        filename,
                        functions,
                        profile,
                        templates,
                        source: body,
                        import_directory: cpp_mdtest_import_directory(path),
                    })
                    .is_some()
                {
                    return Err(format!(
                        "`{}` has more than one ```cpp block",
                        path.display()
                    ));
                }
            }
            Some(BlockKind::Click {
                quick_solve,
                checked_only,
            }) => {
                if mdtest.click_source.replace(body).is_some() {
                    return Err(format!(
                        "`{}` has more than one ```click block",
                        path.display()
                    ));
                }
                mdtest.click_start_line = start_line;
                mdtest.quick_solve = quick_solve;
                mdtest.checked_only = checked_only;
            }
            Some(BlockKind::Expect) => {
                let expectation = parse_expectation(path, start_line, &body)?;
                if mdtest.expectation.replace(expectation).is_some() {
                    return Err(format!(
                        "`{}` has more than one ```expect block",
                        path.display()
                    ));
                }
            }
            None => {}
        }
    }

    if mdtest.cpp_source.is_some() && !mdtest.c_sources.is_empty() {
        return Err(format!(
            "`{}` mixes ```c and ```cpp source blocks",
            path.display()
        ));
    }

    Ok(mdtest)
}

/// Reads and extracts an mdtest from disk.
pub fn read_mdtest(path: &Path) -> Result<MdTest, String> {
    let source = fs::read_to_string(path)
        .map_err(|error| format!("failed to read `{}`: {error}", path.display()))?;
    parse_mdtest(path, &source)
}

/// Keep an mdtest's explicit project configuration when selecting the
/// verification route. Plain unconfigured C mdtests retain the direct source
/// route used by the existing corpus.
pub fn read_mdtest_project_if_needed(
    path: &Path,
    click_source: &str,
    inputs: &VerificationInput,
) -> Result<Option<ClickProject>, String> {
    let mdtest = read_mdtest(path)?;
    let container = SourceContainer::new(
        path.file_name()
            .unwrap_or(path.as_os_str())
            .to_string_lossy()
            .into_owned(),
        mdtest.click_start_line.saturating_sub(1),
    );
    let sites =
        match crate::surface::click_import_sites_in_container(click_source, Some(&container)) {
            Ok(sites) => sites,
            // Project discovery must not turn an expected lexical refusal into
            // a fixture setup failure. The direct verifier will report the same
            // tokenizer error before it can use any declaration or import.
            Err(_) if matches!(inputs, VerificationInput::Bundle(_)) => return Ok(None),
            Err(error) => return Err(error.concise_report()),
        };
    let has_imports = !sites.is_empty();
    let config_path = containing_directory(path).join("click.project.json");
    let has_config = match fs::symlink_metadata(&config_path) {
        Ok(_) => true,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
        Err(error) => {
            return Err(format!(
                "failed to inspect `{}`: {error}",
                config_path.display()
            ));
        }
    };
    if has_imports || has_config || matches!(inputs, VerificationInput::PreparedProgram(_)) {
        read_mdtest_click_project(path, &mdtest, click_source).map(Some)
    } else {
        Ok(None)
    }
}

/// Loads an mdtest's Click project with each fenced block placed in the
/// markdown file, so diagnostics in the ```click and ```c blocks name the
/// line of the `.md` file that holds them rather than a line of the block.
/// Every tool that names an mdtest's claims loads it this way, so a claim
/// carries the same `FILE:LINE:COLUMN` name in `click verify`, `click audit`,
/// `click expand`, and `click profile`.
pub fn read_mdtest_click_project(
    path: &Path,
    mdtest: &MdTest,
    click_source: &str,
) -> Result<ClickProject, String> {
    let line_offset = mdtest.click_start_line.saturating_sub(1);
    let mut project = read_click_project_at_root_with_offset(
        path,
        click_source,
        containing_directory(path),
        line_offset,
    )?
    .with_entry_line_offset(line_offset);
    let entry = project.entry().to_owned();
    for ((filename, _), start_line) in mdtest.c_sources.iter().zip(&mdtest.c_start_lines) {
        project = project.with_c_source_container(
            filename.clone(),
            SourceContainer::new(entry.as_str(), start_line.saturating_sub(1)),
        );
    }
    Ok(project)
}

const CPP_IMPORT_REFRESH: &str = "run scripts/refresh-cpp-imports.sh to export it again";

/// `cpp-imports/<stem>` beside the mdtest at `path`.
fn cpp_mdtest_import_directory(path: &Path) -> Option<PathBuf> {
    Some(path.parent()?.join("cpp-imports").join(path.file_stem()?))
}

/// The lock and artifacts in a C++ import, by their paths inside it.
fn cpp_import_files(directory: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut pending = vec![PathBuf::from(crate::project::ARTIFACT_DIRECTORY)];
    while let Some(relative) = pending.pop() {
        let entries = fs::read_dir(directory.join(&relative))
            .map_err(|error| format!("failed to read `{}`: {error}", relative.display()))?;
        for entry in entries {
            let entry = entry.map_err(|error| error.to_string())?;
            let child = relative.join(entry.file_name());
            if entry
                .file_type()
                .map_err(|error| error.to_string())?
                .is_dir()
            {
                pending.push(child);
            } else {
                files.push(child);
            }
        }
    }
    files.sort();
    Ok(files)
}

/// Copies a C++ import's lock and artifacts from one project directory to
/// another.
fn copy_cpp_import(from: &Path, to: &Path) -> Result<(), String> {
    for relative in cpp_import_files(from)? {
        let destination = to.join(&relative);
        if let Some(parent) = destination.parent() {
            fs::create_dir_all(parent)
                .map_err(|error| format!("failed to create `{}`: {error}", parent.display()))?;
        }
        fs::copy(from.join(&relative), &destination)
            .map_err(|error| format!("failed to copy `{}`: {error}", relative.display()))?;
    }
    Ok(())
}

/// Prepares the source representation consumed by every mdtest driver. C++
/// fences go through the same locked semantic import as ordinary C++ sidecars;
/// they never fall back to the C parser.
pub fn prepare_mdtest_inputs(mdtest: &MdTest) -> Result<VerificationInput, String> {
    prepare_mdtest_inputs_with_policy(mdtest, false)
}

fn prepare_mdtest_inputs_with_policy(
    mdtest: &MdTest,
    locked: bool,
) -> Result<VerificationInput, String> {
    let Some(cpp) = &mdtest.cpp_source else {
        return Ok(VerificationInput::Bundle(mdtest.c_sources.clone()));
    };
    let fixture = CppMdTestProject::materialize(cpp)?;
    let checked_in = cpp
        .import_directory
        .as_ref()
        .filter(|directory| directory.join(crate::project::LOCK_NAME).is_file());
    if let Some(checked_in) = checked_in {
        copy_cpp_import(checked_in, &fixture.directory)?;
    } else if !locked && let Ok(exporter) = crate::languages::cpp::resolve_exporter() {
        // A fixture written outside the corpus, as a command test writes one,
        // has nothing checked in; the pinned exporter imports it directly.
        fixture.project.lock_with_cpp_exporter(Some(&exporter))?;
    } else {
        return Err(match &cpp.import_directory {
            Some(directory) => format!(
                "this C++ mdtest has no checked-in import at `{}`; {CPP_IMPORT_REFRESH}",
                directory.display()
            ),
            None => format!("this C++ mdtest has no checked-in import; {CPP_IMPORT_REFRESH}"),
        });
    }
    let source = fs::canonicalize(fixture.directory.join(&cpp.filename)).ok();
    let prepared = fixture
        .project
        .prepared_sources(&[(cpp.filename.clone(), source)])
        .map_err(|error| format!("{error}\n  for a C++ mdtest, {CPP_IMPORT_REFRESH}"))?;
    match prepared {
        Some(crate::project::UnitSelection::Program(program)) => {
            Ok(VerificationInput::PreparedProgram(program))
        }
        _ => Err("the C++ mdtest project does not prepare its source".into()),
    }
}

/// Exports a C++ mdtest with the pinned exporter at `exporter`, returning the
/// files its checked-in import holds by their paths inside that import.
pub fn export_cpp_mdtest_import(
    mdtest: &MdTest,
    exporter: &Path,
) -> Result<BTreeMap<PathBuf, Vec<u8>>, String> {
    let cpp = mdtest
        .cpp_source
        .as_ref()
        .ok_or("only a C++ mdtest has an import")?;
    let fixture = CppMdTestProject::materialize(cpp)?;
    fixture.project.lock_with_cpp_exporter(Some(exporter))?;
    let mut files = BTreeMap::new();
    for relative in cpp_import_files(&fixture.directory)? {
        let bytes = fs::read(fixture.directory.join(&relative))
            .map_err(|error| format!("failed to read `{}`: {error}", relative.display()))?;
        files.insert(relative, bytes);
    }
    Ok(files)
}

/// A C++ mdtest's one-unit project, written to a temporary directory that is
/// removed when this is dropped.
struct CppMdTestProject {
    directory: PathBuf,
    project: crate::project::Project,
}

impl CppMdTestProject {
    fn materialize(cpp: &CppMdTestSource) -> Result<Self, String> {
        static NEXT_MDTEST_IMPORT: AtomicUsize = AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "click-cpp-mdtest-{}-{}",
            std::process::id(),
            NEXT_MDTEST_IMPORT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory)
            .map_err(|error| format!("failed to create C++ mdtest directory: {error}"))?;
        let remove = |error: String| {
            let _ = fs::remove_dir_all(&directory);
            error
        };
        fs::write(directory.join(&cpp.filename), &cpp.source)
            .map_err(|error| remove(format!("failed to materialize C++ mdtest source: {error}")))?;
        let mut source = serde_json::json!({
            "functions": &cpp.functions,
            "exception_behavior": &cpp.profile,
        });
        // Named only when there are any, so the description of a fixture
        // without one is as it was.
        if !cpp.templates.is_empty() {
            source["templates"] = serde_json::json!(&cpp.templates);
        }
        let project = serde_json::json!({"units": {"fixture": {
            "language": "c++",
            "exceptions": cpp.profile == "scalar_int32",
            "args": ["-funsigned-char", "-ffreestanding", "-nostdinc", "-nostdinc++"],
            "sources": {&cpp.filename: source},
        }}});
        let project_file = directory.join(crate::project::FILE_NAME);
        fs::write(
            &project_file,
            serde_json::to_vec_pretty(&project).map_err(|error| remove(error.to_string()))?,
        )
        .map_err(|error| remove(format!("failed to materialize C++ mdtest project: {error}")))?;
        let project = crate::project::Project::load(&project_file).map_err(remove)?;
        Ok(Self { directory, project })
    }
}

impl Drop for CppMdTestProject {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.directory);
    }
}

enum BlockKind {
    C {
        filename: String,
    },
    Cpp {
        filename: String,
        functions: Vec<String>,
        profile: String,
        templates: Vec<String>,
    },
    Click {
        quick_solve: bool,
        checked_only: bool,
    },
    Expect,
}

fn block_kind(path: &Path, line: usize, info: &str) -> Result<Option<BlockKind>, String> {
    let mut parts = info.split_whitespace();
    let Some(kind) = parts.next() else {
        return Ok(None);
    };
    match kind {
        "c" => {
            let attributes = parts.collect::<Vec<_>>();
            let [attribute] = attributes.as_slice() else {
                return Err(format!(
                    "`{}` has invalid C fence at line {line}: expected exactly `c filename=NAME`",
                    path.display()
                ));
            };
            let Some(filename) = attribute.strip_prefix("filename=") else {
                return Err(format!(
                    "`{}` has invalid C fence at line {line}: expected `filename=NAME`, got `{attribute}`",
                    path.display()
                ));
            };
            if filename.is_empty() {
                return Err(format!(
                    "`{}` has empty C filename at line {line}",
                    path.display()
                ));
            }
            Ok(Some(BlockKind::C {
                filename: filename.to_string(),
            }))
        }
        "click" => {
            let mode = parts.clone().next();
            let quick_solve = mode == Some("quick-solve");
            let checked_only = mode == Some("checked-only");
            if quick_solve || checked_only {
                parts.next();
            }
            if let Some(extra) = parts.next() {
                if extra.starts_with("resource_semantics=") {
                    return Err(retired_resource_semantics_setting(&format!(
                        "{}:{line}",
                        path.display()
                    )));
                }
                return Err(format!(
                    "`{}` has unexpected `{extra}` metadata on the `click` fence at line {line}",
                    path.display()
                ));
            }
            Ok(Some(BlockKind::Click {
                quick_solve,
                checked_only,
            }))
        }
        "expect" => {
            if let Some(extra) = parts.next() {
                return Err(format!(
                    "`{}` has unexpected `{extra}` metadata on the `expect` fence at line {line}",
                    path.display()
                ));
            }
            Ok(Some(BlockKind::Expect))
        }
        "cpp" => {
            let attributes = parts.collect::<Vec<_>>();
            // A class template verified once for every type argument is
            // named with its parameters, several separated by `;`:
            // `templates=Cell<T>`.
            let (attributes, templates) = match attributes.as_slice() {
                [rest @ .., last] if last.starts_with("templates=") => (
                    rest,
                    last["templates=".len()..]
                        .split(';')
                        .map(str::to_string)
                        .collect::<Vec<_>>(),
                ),
                all => (all, Vec::new()),
            };
            let [filename, function, profile] = attributes else {
                return Err(format!(
                    "`{}` has invalid C++ fence at line {line}: expected `cpp filename=NAME.cpp function=NAME[;NAME] profile=normal_only|scalar_int32 [templates=NAME<T>]`",
                    path.display()
                ));
            };
            let filename = filename.strip_prefix("filename=").ok_or_else(|| {
                format!(
                    "`{}` has invalid C++ filename at line {line}",
                    path.display()
                )
            })?;
            if !filename.ends_with(".cpp")
                || Path::new(filename)
                    .file_name()
                    .and_then(|name| name.to_str())
                    != Some(filename)
                || filename == ".cpp"
            {
                return Err(format!(
                    "`{}` has invalid C++ filename `{filename}` at line {line}: use a local .cpp basename",
                    path.display()
                ));
            }
            // Several functions are separated by `;`, as templates are.
            let function = function
                .strip_prefix("function=")
                .filter(|value| value.split(';').all(|name| !name.is_empty()))
                .ok_or_else(|| {
                    format!(
                        "`{}` has invalid C++ function at line {line}",
                        path.display()
                    )
                })?;
            let profile = profile.strip_prefix("profile=").ok_or_else(|| {
                format!(
                    "`{}` has invalid C++ profile at line {line}",
                    path.display()
                )
            })?;
            if !matches!(profile, "normal_only" | "scalar_int32") {
                return Err(format!(
                    "`{}` has unsupported C++ profile `{profile}` at line {line}",
                    path.display()
                ));
            }
            Ok(Some(BlockKind::Cpp {
                filename: filename.to_string(),
                functions: function.split(';').map(str::to_string).collect(),
                profile: profile.to_string(),
                templates,
            }))
        }
        _ => Ok(None),
    }
}

fn parse_expectation(path: &Path, line: usize, body: &str) -> Result<MdTestExpectation, String> {
    let body = body.trim();
    if body == "pass" {
        return Ok(MdTestExpectation::Pass);
    }
    if let Some(message) = body.strip_prefix("fail:") {
        return Ok(MdTestExpectation::FailContains(message.trim().to_string()));
    }
    Err(format!(
        "`{}` has invalid expectation at line {line}: expected `pass` or `fail: substring`, got `{body}`",
        path.display()
    ))
}

/// Lists the `.md` files under `path`: `path` itself when it is one, or the
/// markdown files directly inside it. Returned paths are sorted.
pub fn find_mdtests(path: &Path) -> Result<Vec<PathBuf>, String> {
    if path.is_file() {
        if !looks_like_mdtest(path) {
            return Err(format!("`{}` is not a markdown test", path.display()));
        }
        return Ok(vec![path.to_path_buf()]);
    }
    if !path.is_dir() {
        return Err(format!("`{}` is not a file or directory", path.display()));
    }
    let mut paths = files_with_extension(path, "md")?;
    paths.sort();
    if paths.is_empty() {
        return Err(format!("`{}` contains no markdown tests", path.display()));
    }
    Ok(paths)
}

/// Returns true when the path names a markdown file, so a driver can pick
/// mdtest mode over example-project mode from the argument alone.
pub fn looks_like_mdtest(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "md")
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod scaling_tests {
    include!("scaling_tests/inputs.rs");
}
