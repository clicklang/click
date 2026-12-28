//! Strict, reproducible compiler-backed C imports.
//!
//! This module owns the declarative import/lock format.  Process ownership is
//! deliberately delegated to `compiler_process`; this layer validates the
//! invocation and states dependencies during explicit refresh. Ordinary
//! loading checks the recorded artifact without running the compiler.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs::{self, OpenOptions};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::option_profile::OptionProfile;
use super::source_map::CSourceMap;
use super::standard_macros::standard_macro_origin;
use super::syntax::PromiseAttributes;
use super::system_headers::{self, HeaderKind};
use super::target::{COptimization, CTarget};
use crate::languages::compiler_process::{CompilerLimits, run_compiler};
use crate::languages::envelope::{self, Entry, SourceParts};
use crate::languages::inputs::{
    Leaf, hex_digest, open_regular, path_identity, read_regular, read_stable,
};
use crate::source::write_file_atomically;

const LOCK_SCHEMA: u32 = 3;
const MAX_CONFIG_BYTES: usize = 1 << 20;
const MAX_SOURCES: usize = 4096;
const MAX_ARGUMENTS: usize = 4096;
const MAX_ARGUMENT_BYTES: usize = 1 << 20;
const MAX_SOURCE_BYTES: u64 = 64 << 20;
const MAX_ARTIFACT_BYTES: usize = 64 << 20;
const MAX_DEPENDENCIES: usize = 100_000;
const MAX_ROOT_ENTRIES: usize = 200_000;
const MAX_ROOT_BYTES: u64 = 512 << 20;
const MAX_PROJECT_ARTIFACT_BYTES: usize = 128 << 20;

#[derive(Clone, Debug)]
pub struct PreparedCImport {
    inner: Arc<PreparedInner>,
}

#[derive(Debug)]
struct PreparedInner {
    target: CTarget,
    logical_source: String,
    source: String,
    source_map: CSourceMap,
    identity: String,
    promises: PromiseAttributes,
}

impl PreparedCImport {
    pub fn target(&self) -> CTarget {
        self.inner.target
    }

    pub fn logical_source(&self) -> &str {
        &self.inner.logical_source
    }
    pub fn source(&self) -> &str {
        &self.inner.source
    }
    pub fn source_map(&self) -> &CSourceMap {
        &self.inner.source_map
    }
    pub fn identity(&self) -> &str {
        &self.inner.identity
    }
    /// Whether the frontend accepts GCC's optimizer-promise attributes in
    /// this import: refused when its option profile accepts optimization.
    pub fn promise_attributes(&self) -> PromiseAttributes {
        self.inner.promises
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn for_test(logical_source: &str, source: &str) -> Self {
        Self::for_test_with(logical_source, source, PromiseAttributes::Accept)
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn for_test_on(target: CTarget, logical_source: &str, source: &str) -> Self {
        let mut import = Self::for_test(logical_source, source);
        Arc::get_mut(&mut import.inner)
            .expect("a fresh test import is unshared")
            .target = target;
        import
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn for_test_with(logical_source: &str, source: &str, promises: PromiseAttributes) -> Self {
        let (source, source_map) = CSourceMap::decode(source).expect("test source map");
        Self {
            inner: Arc::new(PreparedInner {
                target: CTarget::SUPPORTED,
                logical_source: logical_source.to_string(),
                source,
                source_map,
                identity: format!("test-{logical_source}"),
                promises,
            }),
        }
    }
}

/// A project unit with paths resolved for capture or replay.
#[derive(Debug)]
struct Config<'a> {
    unit: &'a UnitConfig,
    compiler: PathBuf,
    working_directory: String,
    config_directory: &'a Path,
    /// An external unit root needs its own dependency checks on replay.
    unit_directory: Option<PathBuf>,
}

/// Match switches at argument positions, excluding operands of paired options.
fn has_switch(args: &[String], flag: &str) -> bool {
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if arg == flag {
            return true;
        }
        if matches!(
            arg.as_str(),
            "-D" | "-U" | "-I" | "-iquote" | "-isystem" | "-include"
        ) {
            args.next();
        }
    }
    false
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Lock {
    schema: u32,
    config_sha256: String,
    target: String,
    /// The target's mode; absent from a lock prepared before targets were
    /// spelled as a triple and a mode.
    #[serde(default)]
    mode: String,
    compiler_path: String,
    working_directory: String,
    config_directory: String,
    invocation_sha256: String,
    /// The configured option profile, recorded beside the full argument
    /// vectors it admitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    option_profile: Option<String>,
    /// [`system_headers::catalog_digest`] of the Click header set the
    /// compiler searched; a lock without it is refused.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    click_header_catalog_sha256: Option<String>,
    /// A project unit's source root at preparation, when it lies outside
    /// `config_directory`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    unit_directory: Option<String>,
    toolchain: ToolchainIdentity,
    sources: Vec<LockedSource>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct ToolchainIdentity {
    driver_sha256: String,
    cc1_path: String,
    cc1_sha256: String,
    resource_files: BTreeMap<String, String>,
    specs_path: Option<String>,
    specs_sha256: Option<String>,
    abi_probe_sha256: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LockedSource {
    logical_source: String,
    path: String,
    args: Vec<String>,
    functions: Vec<String>,
    artifact: String,
    source_sha256: String,
    artifact_sha256: String,
    artifact_bytes: usize,
    dependencies: BTreeMap<String, String>,
    local_dependencies: BTreeMap<String, String>,
    /// Dependencies under the lock's `unit_directory`, relative to it.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    unit_dependencies: BTreeMap<String, String>,
    /// The Click system headers the compiler opened, by header name, with
    /// the SHA-256 of the text it read.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    click_headers: BTreeMap<String, String>,
    /// The headers `__has_include` was told do not exist.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    absent_headers: BTreeSet<String>,
    /// Project and unit headers the compiler opened through a symbolic link,
    /// by the path it opened, with their digests. `dependencies` names a
    /// link's target, so it cannot tell that the link has moved.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    linked_headers: BTreeMap<String, String>,
}

/// A C unit's section of its project lock entry: what the envelope's common
/// fields do not record (`crate::languages::envelope`).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Section {
    schema: u32,
    target: String,
    mode: String,
    compiler_path: String,
    working_directory: String,
    config_directory: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    option_profile: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    click_header_catalog_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    unit_directory: Option<String>,
    toolchain: ToolchainIdentity,
    sources: Vec<SectionSource>,
}

/// One source's part of a C unit's section, in the unit's source order.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SectionSource {
    logical_source: String,
    path: String,
    args: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    functions: Vec<String>,
    local_dependencies: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    unit_dependencies: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    click_headers: BTreeMap<String, String>,
    /// The headers `__has_include` was told do not exist.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    absent_headers: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    linked_headers: BTreeMap<String, String>,
}

const LANGUAGE: &str = "c";

/// The envelope entry recording `lock`. A source's inputs are its own digest,
/// keyed by its path, and the digests of the headers the compiler opened.
fn lock_entry(lock: Lock) -> Entry {
    let mut sources = BTreeMap::new();
    let mut section_sources = Vec::with_capacity(lock.sources.len());
    for locked in lock.sources {
        let mut inputs = locked.dependencies;
        inputs.insert(locked.path.clone(), locked.source_sha256);
        sources.insert(
            locked.logical_source.clone(),
            SourceParts {
                inputs,
                artifact: envelope::Artifact {
                    path: locked.artifact,
                    sha256: locked.artifact_sha256,
                    bytes: locked.artifact_bytes,
                },
            },
        );
        section_sources.push(SectionSource {
            logical_source: locked.logical_source,
            path: locked.path,
            args: locked.args,
            functions: locked.functions,
            local_dependencies: locked.local_dependencies,
            unit_dependencies: locked.unit_dependencies,
            click_headers: locked.click_headers,
            absent_headers: locked.absent_headers,
            linked_headers: locked.linked_headers,
        });
    }
    let section = Section {
        schema: lock.schema,
        target: lock.target,
        mode: lock.mode,
        compiler_path: lock.compiler_path,
        working_directory: lock.working_directory,
        config_directory: lock.config_directory,
        option_profile: lock.option_profile,
        click_header_catalog_sha256: lock.click_header_catalog_sha256,
        unit_directory: lock.unit_directory,
        toolchain: lock.toolchain,
        sources: section_sources,
    };
    Entry::new(
        LANGUAGE,
        lock.config_sha256,
        envelope::Frontend {
            name: "gcc".into(),
            identity: lock.invocation_sha256,
        },
        sources,
        serde_json::to_value(section).expect("a C lock section serializes"),
    )
}

/// The lock `entry` records.
fn entry_lock(entry: &Entry) -> Result<Lock, String> {
    let section = Section::deserialize(entry.section(LANGUAGE).expect("parsed for C"))
        .map_err(|error| format!("parse the C lock section: {error}"))?;
    if section.sources.len() != entry.sources.len() {
        return Err("the C lock section and the lock's sources differ".into());
    }
    let mut sources = Vec::with_capacity(section.sources.len());
    for part in section.sources {
        let recorded = entry.sources.get(&part.logical_source).ok_or_else(|| {
            format!(
                "the C lock section names a source `{}` the lock lacks",
                part.logical_source
            )
        })?;
        let mut dependencies = recorded.inputs.clone();
        let source_sha256 = dependencies
            .remove(&part.path)
            .ok_or_else(|| format!("the lock records no digest of the source `{}`", part.path))?;
        sources.push(LockedSource {
            logical_source: part.logical_source,
            path: part.path,
            args: part.args,
            functions: part.functions,
            artifact: recorded.artifact.path.clone(),
            source_sha256,
            artifact_sha256: recorded.artifact.sha256.clone(),
            artifact_bytes: recorded.artifact.bytes,
            dependencies,
            local_dependencies: part.local_dependencies,
            unit_dependencies: part.unit_dependencies,
            click_headers: part.click_headers,
            absent_headers: part.absent_headers,
            linked_headers: part.linked_headers,
        });
    }
    Ok(Lock {
        schema: section.schema,
        config_sha256: entry.unit.clone(),
        target: section.target,
        mode: section.mode,
        compiler_path: section.compiler_path,
        working_directory: section.working_directory,
        config_directory: section.config_directory,
        invocation_sha256: entry.frontend.identity.clone(),
        option_profile: section.option_profile,
        click_header_catalog_sha256: section.click_header_catalog_sha256,
        unit_directory: section.unit_directory,
        toolchain: section.toolchain,
        sources,
    })
}

#[derive(Clone, Copy)]
enum ConfigUse {
    Prepare,
    Load,
}

#[derive(Clone, Debug)]
struct Preprocessed {
    artifact: Vec<u8>,
    dependencies: BTreeMap<String, String>,
    local_dependencies: BTreeMap<String, String>,
    unit_dependencies: BTreeMap<String, String>,
    click_headers: BTreeMap<String, String>,
    absent_headers: BTreeSet<String>,
    linked_headers: BTreeMap<String, String>,
    source_sha256: String,
}

/// Click's system headers for one target, written to a private directory
/// for the duration of a lock refresh and removed afterwards.
#[derive(Debug)]
struct ClickHeaderDir {
    root: PathBuf,
    root_text: String,
    kinds: BTreeMap<&'static str, HeaderKind>,
    catalog_sha256: String,
}

impl Drop for ClickHeaderDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[derive(Clone, Debug)]
struct Context<'a> {
    config: &'a Config<'a>,
    click_headers: &'a ClickHeaderDir,
    toolchain: ToolchainIdentity,
    toolchain_generation: BTreeMap<String, FileState>,
    roots: Vec<PathBuf>,
    exclusions: BTreeSet<PathBuf>,
    before: SourceRootInventory,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FileState {
    kind: u8,
    len: u64,
    modified: u128,
    changed: u128,
    inode: u64,
    content_sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SourceRootInventory {
    entries: BTreeMap<String, FileState>,
    bytes: u64,
}

/// A C unit of a Click project, as `click.project.json` describes it.
#[derive(Clone, Debug)]
pub(crate) struct UnitConfig {
    /// The absolute path of `click.project.json`; its directory is the
    /// project root that artifact paths are relative to.
    pub project_file: PathBuf,
    pub lock_path: PathBuf,
    pub unit_name: String,
    /// The digest of the unit's description, which its lock records.
    pub unit_digest: String,
    pub target: CTarget,
    pub optimization: COptimization,
    pub compiler: PathBuf,
    /// The unit's source root, relative to the project root.
    pub root: String,
    pub environment: BTreeMap<String, String>,
    pub option_profile: Option<String>,
    pub sources: Vec<UnitSource>,
}

#[derive(Clone, Debug)]
pub(crate) struct UnitSource {
    /// The source's path relative to the unit root; also its logical name.
    pub path: String,
    pub args: Vec<String>,
    /// The artifact's path relative to the project root.
    pub artifact: String,
    /// With dependency-closure projection only selected roots and their dependencies are imported.
    pub projection: Option<String>,
    pub functions: Vec<String>,
}

/// Prepares a project unit: its lock entry and the artifacts to write.
pub(crate) fn prepare_unit(unit: &UnitConfig) -> Result<(Entry, Vec<(PathBuf, Vec<u8>)>), String> {
    let config = unit_config(unit, ConfigUse::Prepare).map_err(bounded_error)?;
    let (lock, artifacts) = build_lock(&config).map_err(bounded_error)?;
    let lock = portable_lock(&config, lock)?;
    Ok((lock_entry(lock), artifacts))
}

/// The lock with the project and unit roots it records replaced by their
/// labels, and the invocation digest that binds those paths computed over
/// the labels. Loading compares that digest only with the lock's own
/// recorded fields and resolves dependencies by stripping the recorded root,
/// so the labelled lock loads from any checkout.
fn portable_lock(config: &Config<'_>, lock: Lock) -> Result<Lock, String> {
    let project = PathBuf::from(&lock.config_directory);
    let unit = lock.unit_directory.as_ref().map(PathBuf::from);
    let mut roots = vec![("$project", project.as_path())];
    if let Some(unit) = &unit {
        roots.push(("$unit", unit.as_path()));
    }
    let labels = crate::languages::portable_paths::PathLabels::new(&roots)?;
    let text = serde_json::to_string(&lock).map_err(|e| format!("encode import lock: {e}"))?;
    let mut lock: Lock = serde_json::from_str(&labels.to_portable(&text))
        .map_err(|e| format!("encode import lock: {e}"))?;
    lock.invocation_sha256 = invocation_digest(
        config.unit.target,
        config.unit.optimization,
        &lock.compiler_path,
        &lock.working_directory,
        &config.unit.environment,
        &lock.toolchain,
    );
    Ok(lock)
}

/// Loads a project unit's sources from its lock entry.
pub(crate) fn load_unit(
    unit: &UnitConfig,
    lock: &serde_json::Value,
    spellings: &BTreeMap<&str, (usize, &str)>,
) -> Result<Vec<(usize, PreparedCImport)>, String> {
    let config = unit_config(unit, ConfigUse::Load).map_err(bounded_error)?;
    let entry = Entry::parse(LANGUAGE, &unit.unit_name, lock)?;
    let lock = entry_lock(&entry)?;
    load_locked(&config, &lock)
        .map_err(bounded_error)?
        .into_iter()
        .map(|(logical_source, clean, map)| {
            let (index, spelling) = spellings[logical_source];
            Ok((
                index,
                PreparedCImport {
                    inner: Arc::new(PreparedInner {
                        target: unit.target,
                        identity: entry.checked_identity(LANGUAGE, logical_source)?,
                        logical_source: spelling.to_owned(),
                        source: clean,
                        source_map: map,
                        promises: if unit.optimization.optimizes() {
                            PromiseAttributes::Refuse
                        } else {
                            PromiseAttributes::Accept
                        },
                    }),
                },
            ))
        })
        .collect()
}

fn unit_config(unit: &UnitConfig, use_for: ConfigUse) -> Result<Config<'_>, String> {
    let config_directory = unit
        .project_file
        .parent()
        .ok_or("project file has no parent directory")?;
    // Check the exact driver spelling even on replay, which does not require GCC.
    if !matches!(
        unit.compiler.to_str(),
        Some("/usr/bin/gcc" | "/usr/bin/x86_64-linux-gnu-gcc-13")
    ) {
        return Err(
            "unsupported C compiler. Use /usr/bin/gcc or /usr/bin/x86_64-linux-gnu-gcc-13".into(),
        );
    }
    let compiler = match use_for {
        ConfigUse::Prepare => {
            fs::canonicalize(&unit.compiler).map_err(|e| format!("resolve compiler: {e}"))?
        }
        ConfigUse::Load => unit.compiler.clone(),
    };
    let working_directory = absolute_path(Path::new(&unit.root), config_directory)?
        .to_string_lossy()
        .into_owned();
    let unit_root = fs::canonicalize(&working_directory).map_err(|error| {
        format!(
            "resolve the root `{}` of unit `{}`: {error}",
            unit.root, unit.unit_name
        )
    })?;
    let project_root = fs::canonicalize(config_directory)
        .map_err(|error| format!("resolve project root: {error}"))?;
    let config = Config {
        unit,
        compiler,
        working_directory,
        config_directory,
        unit_directory: (!unit_root.starts_with(project_root)).then_some(unit_root),
    };
    validate_config(&config, use_for)?;
    Ok(config)
}

fn load_locked<'a>(
    config: &Config<'a>,
    lock: &Lock,
) -> Result<Vec<(&'a str, String, CSourceMap)>, String> {
    let locked_by_name = validate_lock_shape(lock, config)?;
    if lock.option_profile != config.unit.option_profile {
        return Err("import lock option profile does not match the import config".into());
    }
    if lock.config_sha256 != config.unit.unit_digest {
        return Err(format!(
            "the project lock for unit `{}` does not match its description in `click.project.json`; run `click capture` to prepare it again",
            config.unit.unit_name
        ));
    }
    if lock.unit_directory.is_some() != config.unit_directory.is_some() {
        return Err("import lock unit root does not match the project".into());
    }
    if lock.invocation_sha256
        != invocation_digest(
            config.unit.target,
            config.unit.optimization,
            &lock.compiler_path,
            &lock.working_directory,
            &config.unit.environment,
            &lock.toolchain,
        )
    {
        return Err("compiler invocation identity differs from the import lock".into());
    }
    if let Some(catalog) = &lock.click_header_catalog_sha256
        && *catalog != system_headers::catalog_digest(config.unit.target)
    {
        return Err(format!(
            "Click's system headers for {} changed since this import lock was prepared; run `click capture` to prepare the import against them",
            config.unit.target.name()
        ));
    }
    let mut header_digests = None;
    let mut prepared = Vec::with_capacity(config.unit.sources.len());
    let mut artifact_bytes = 0usize;
    for source in &config.unit.sources {
        let locked = locked_by_name
            .get(source.path.as_str())
            .ok_or_else(|| format!("lock has no source `{}`", source.path))?;
        validate_locked_source(source, locked, config, lock, &mut header_digests)?;
        let artifact_path = resolve_artifact(config, &source.artifact)?;
        let existing = read_stable(
            &artifact_path,
            MAX_ARTIFACT_BYTES,
            "locked artifact",
            Leaf::Follow,
        )?;
        charge_artifact_bytes(&mut artifact_bytes, existing.len())?;
        if existing.len() != locked.artifact_bytes
            || hex_digest(&existing) != locked.artifact_sha256
        {
            return Err(format!(
                "locked artifact `{}` differs from its lock",
                artifact_path.display()
            ));
        }
        let text = std::str::from_utf8(&existing)
            .map_err(|e| format!("compiler output is not UTF-8: {e}"))?;
        let native_roots = has_switch(&source.args, "-std=c89")
            && source.functions.iter().any(|name| !name.contains(':'));
        let (mut clean, map) = if native_roots {
            CSourceMap::decode_native_roots(text)?
        } else {
            CSourceMap::decode(text)?
        };
        if source.projection.is_some() {
            clean = super::projection::project_dependency_closure_with_options(
                &clean,
                &map,
                &source.functions,
                native_roots,
                native_roots && has_switch(&source.args, "-fvisibility=hidden"),
            )
            .map_err(|reason| {
                format!(
                    "dependency-closure projection of `{}`: {reason}",
                    source.path
                )
            })?
            .text;
        }
        prepared.push((source.path.as_str(), clean, map));
    }
    Ok(prepared)
}

/// Runs the compiler for every source and returns the lock with the
/// artifacts it describes, without writing either.
fn build_lock(config: &Config<'_>) -> Result<(Lock, Vec<(PathBuf, Vec<u8>)>), String> {
    let click_headers = materialize_click_headers(config.unit.target)?;
    let context = make_context(config, &click_headers)?;
    let mut results = Vec::with_capacity(config.unit.sources.len());
    let mut artifact_bytes = 0usize;
    for source in &config.unit.sources {
        let result = preprocess(&context, source)?;
        charge_artifact_bytes(&mut artifact_bytes, result.artifact.len())?;
        results.push((source, result));
    }
    verify_roots(&context)?;
    let config_directory = fs::canonicalize(config.config_directory)
        .map_err(|error| format!("resolve project root: {error}"))?;
    let mut locked = Vec::with_capacity(results.len());
    let mut artifacts = Vec::with_capacity(results.len());
    for (source, result) in results {
        locked.push(LockedSource {
            logical_source: source.path.clone(),
            path: source.path.clone(),
            args: source.args.clone(),
            functions: source.functions.clone(),
            artifact: source.artifact.clone(),
            source_sha256: result.source_sha256,
            artifact_sha256: hex_digest(&result.artifact),
            artifact_bytes: result.artifact.len(),
            dependencies: result.dependencies,
            local_dependencies: result.local_dependencies,
            unit_dependencies: result.unit_dependencies,
            click_headers: result.click_headers,
            absent_headers: result.absent_headers,
            linked_headers: result.linked_headers,
        });
        artifacts.push((resolve_artifact(config, &source.artifact)?, result.artifact));
    }
    let lock = Lock {
        schema: LOCK_SCHEMA,
        config_sha256: config.unit.unit_digest.clone(),
        target: CTarget::TRIPLE.to_string(),
        mode: config.unit.target.mode().to_string(),
        compiler_path: config.compiler.to_string_lossy().into_owned(),
        working_directory: config.working_directory.clone(),
        config_directory: config_directory.to_string_lossy().into_owned(),
        // Filled by portable_lock once the paths have their final spellings.
        invocation_sha256: String::new(),
        option_profile: config.unit.option_profile.clone(),
        click_header_catalog_sha256: Some(click_headers.catalog_sha256.clone()),
        unit_directory: config
            .unit_directory
            .as_ref()
            .map(|path| path.to_string_lossy().into_owned()),
        toolchain: context.toolchain,
        sources: locked,
    };
    Ok((lock, artifacts))
}

fn make_context<'a>(
    config: &'a Config<'a>,
    click_headers: &'a ClickHeaderDir,
) -> Result<Context<'a>, String> {
    if current_config_digest(config)? != config.unit.unit_digest {
        return Err("import config changed while it was being loaded".into());
    }
    let roots = canonicalize_roots(&explicit_roots(config)?)?;
    let exclusions = output_exclusions(config)?;
    let (toolchain, toolchain_generation) = discover_toolchain(config)?;
    let before = inventory_roots(&roots, &exclusions)?;
    if current_config_digest(config)? != config.unit.unit_digest {
        return Err("import config changed while the source inventory was recorded".into());
    }
    Ok(Context {
        config,
        click_headers,
        toolchain,
        toolchain_generation,
        roots,
        exclusions,
        before,
    })
}

/// The digest of the configuration as it now stands on disk, to detect a
/// change during preparation.
fn current_config_digest(config: &Config<'_>) -> Result<String, String> {
    crate::project::Project::load(&config.unit.project_file)?.unit_digest(&config.unit.unit_name)
}

fn preprocess(context: &Context<'_>, source: &UnitSource) -> Result<Preprocessed, String> {
    let invocation_source = Path::new(&source.path);
    let source_path = resolve_source(context.config, &source.path)?;
    let canonical_source = path_identity(&source_path)?;
    if !root_contains(&context.roots, &canonical_source) {
        return Err(format!(
            "source {} is outside the declared input roots",
            source_path.display()
        ));
    }
    let metadata = fs::metadata(&source_path)
        .map_err(|e| format!("read source {}: {e}", source_path.display()))?;
    if !metadata.is_file() {
        return Err(format!(
            "source {} is not a regular file",
            source_path.display()
        ));
    }
    if metadata.len() > MAX_SOURCE_BYTES {
        return Err(format!("source exceeds {} bytes", MAX_SOURCE_BYTES));
    }
    let dep_path = unique_temp_path("click-import-deps", ".d")?;
    let _cleanup = RemoveFile(dep_path.clone());
    let mut args = fixed_args(context.config.unit.target, context.config.unit.optimization);
    if has_switch(&source.args, "-std=c89") {
        // Use the dialect passed by the build and its native feature-test
        // macros. The old modeled-header profile synthesizes POSIX and pthread.
        args.retain(|arg| {
            !matches!(
                arg.as_str(),
                "-std=c11" | "-pthread" | "-D_POSIX_C_SOURCE=200809L"
            )
        });
    }
    args.extend_from_slice(&source.args);
    // Click's headers take the C library's place in GCC's search order:
    // after every `-iquote`, `-I`, and `-isystem` directory the project
    // configures, so a project header found first is used, as GCC would.
    args.extend([
        "-isystem".into(),
        context.click_headers.root_text.clone(),
        "-x".into(),
        "c".into(),
        "-E".into(),
        "-MD".into(),
        "-MF".into(),
        dep_path.to_string_lossy().into_owned(),
        invocation_source.to_string_lossy().into_owned(),
    ]);
    let output = match run_compiler(
        &context.config.compiler,
        &args,
        Path::new(&context.config.working_directory),
        &context.config.unit.environment,
        limits(),
    ) {
        Ok(output) => output,
        Err(error) => {
            let _ = fs::remove_file(&dep_path);
            return Err(format!(
                "preprocess {}: {}",
                source.path,
                explain_compiler_diagnostic(&error, context.click_headers, context.config)
            ));
        }
    };
    let dep = read_regular(
        &dep_path,
        MAX_CONFIG_BYTES,
        "compiler dependency output",
        Leaf::Follow,
    );
    let _ = fs::remove_file(&dep_path);
    let dep = dep?;
    if output.stdout.len() > MAX_ARTIFACT_BYTES {
        return Err(format!(
            "preprocessed artifact exceeds {} bytes",
            MAX_ARTIFACT_BYTES
        ));
    }
    if !output.stderr.is_empty() {
        return Err(format!(
            "compiler diagnostics: {}",
            explain_compiler_diagnostic(
                &String::from_utf8_lossy(&output.stderr),
                context.click_headers,
                context.config
            )
        ));
    }
    let [dependencies, click_headers, mut linked_headers] = parse_dependencies(
        &dep,
        &source_path,
        &context.config.working_directory,
        &context.roots,
        &context.exclusions,
        context.click_headers,
    )?;
    check_macro_tests(context, source, &args, &dep_path, &click_headers)?;
    let absent_headers = check_header_tests(context, source, &source_path, &dependencies, &args)?;
    let artifact = rewrite_click_header_markers(output.stdout, context.click_headers)?;
    let source_sha256 = file_digest(&source_path)?;
    let project_root = fs::canonicalize(context.config.config_directory)
        .map_err(|error| format!("resolve project root: {error}"))?;
    // Like the inventories below, only what a verification host also holds.
    let unit_root = context.config.unit_directory.as_deref();
    let held = |path: &Path| {
        path.starts_with(&project_root) || unit_root.is_some_and(|root| path.starts_with(root))
    };
    linked_headers.retain(|opened, _| {
        held(Path::new(opened)) && fs::canonicalize(opened).is_ok_and(|target| held(&target))
    });
    Ok(Preprocessed {
        local_dependencies: relative_dependencies(&dependencies, Some(&project_root)),
        unit_dependencies: relative_dependencies(
            &dependencies,
            context.config.unit_directory.as_deref(),
        ),
        artifact,
        dependencies,
        click_headers,
        absent_headers,
        linked_headers,
        source_sha256,
    })
}

/// Refuses a source whose conditionals test a standard macro that a Click
/// header it opened leaves out: GCC took the branch for an undefined macro,
/// and the program's own build does not. `-dU` lists each macro whose
/// definition a directive tested, as `#undef` when there was none, and
/// `-Wundef` reports one whose value was read. A use outside a directive
/// stays in the artifact for the parser to refuse if a proof needs it.
fn check_macro_tests(
    context: &Context<'_>,
    source: &UnitSource,
    args: &[String],
    dep_path: &Path,
    click_headers: &BTreeMap<String, String>,
) -> Result<(), String> {
    // A kernel build passes `-nostdinc` itself; a hosted one also has the
    // compiler's own definitions, which `-nostdinc` can drop.
    if click_headers.is_empty() && context.config.unit.target == CTarget::X86_64LinuxKernel {
        return Ok(());
    }
    let mut args = args.to_vec();
    args.extend(["-dU".into(), "-Wundef".into(), "-Wsystem-headers".into()]);
    let mut environment = context.config.unit.environment.clone();
    environment.insert("LC_ALL".into(), "C".into());
    let output = run_compiler(
        &context.config.compiler,
        &args,
        Path::new(&context.config.working_directory),
        &environment,
        limits(),
    );
    let _ = fs::remove_file(dep_path);
    let output = output.map_err(|error| format!("preprocess {}: {error}", source.path))?;
    let listed = String::from_utf8_lossy(&output.stdout);
    let warned = String::from_utf8_lossy(&output.stderr);
    let tested = listed
        .lines()
        .filter_map(|line| line.strip_prefix("#undef "));
    let read = warned.lines().filter_map(|line| {
        let (before, _) = line.split_once("\" is not defined, evaluates to 0")?;
        before.rsplit('"').next()
    });
    for name in tested.chain(read) {
        let name = name.trim();
        // GCC defines its own macros as the dialect requires, except the ones
        // it reads from `<stdc-predef.h>`.
        if name.starts_with("__STDC_")
            && !name.starts_with("__STDC_IEC_")
            && name != "__STDC_ISO_10646__"
        {
            continue;
        }
        if let Some(origin) =
            standard_macro_origin(name, |header| click_headers.contains_key(header))
        {
            return Err(format!(
                "preprocess {}: a conditional cannot test the standard macro `{name}`: {origin}, but Click does not",
                source.path
            ));
        }
    }
    Ok(())
}

/// Refuses a source that asks `__has_include` for a header neither the project
/// nor Click has, but the compiler's own system directories do: the program's
/// build answers yes where the capture answers no. Returns the headers those
/// directories lack too, for the lock to record. A quoted header is no
/// different, since GCC seeks it in the system directories last.
fn check_header_tests(
    context: &Context<'_>,
    source: &UnitSource,
    source_path: &Path,
    dependencies: &BTreeMap<String, String>,
    args: &[String],
) -> Result<BTreeSet<String>, String> {
    // A kernel build has no headers beyond its own tree either.
    if context.config.unit.target == CTarget::X86_64LinuxKernel {
        return Ok(BTreeSet::new());
    }
    let refuse = |problem: String| Err(format!("preprocess {}: {problem}", source.path));
    let working_directory = Path::new(&context.config.working_directory);
    let mut quote_directories = Vec::new();
    let mut words = source.args.iter();
    while let Some(word) = words.next() {
        if let Some(joined) = word.strip_prefix("-iquote") {
            let directory = if joined.is_empty() {
                words.next().map_or("", String::as_str)
            } else {
                joined
            };
            quote_directories.push(working_directory.join(directory));
        }
    }
    // A `-D` can define another name for the operator.
    let mut texts = vec![(source_path, source.args.join("\n"))];
    for path in dependencies.keys().map(Path::new).chain([source_path]) {
        let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        texts.push((path, String::from_utf8_lossy(&bytes).into_owned()));
    }
    let mut asked = BTreeSet::new();
    for (path, text) in &texts {
        for test in header_tests(text) {
            let HeaderTest::Named { name, quoted, next } = test else {
                return refuse(format!(
                    "`__has_include` in {} must name its header there, as in `__has_include(<stdio.h>)`",
                    path.display()
                ));
            };
            // The next header after a project's own is not what a fresh
            // search finds; Click's are last in the order.
            if next && !context.click_headers.kinds.contains_key(name.as_str()) {
                return refuse(format!(
                    "`__has_include_next` cannot test <{name}>, which Click does not supply"
                ));
            }
            let beside = path.parent().into_iter();
            let mut quote_only = beside.chain(quote_directories.iter().map(PathBuf::as_path));
            if !quoted || !quote_only.any(|directory| directory.join(&name).is_file()) {
                asked.insert(name);
            }
        }
    }
    let probe_path = unique_temp_path("click-import-probe", ".c")?;
    let _cleanup = RemoveFile(probe_path.clone());
    // The names GCC finds in no directory `args` gives it.
    let absent = |names: &BTreeSet<String>, mut args: Vec<String>| {
        let tests = names.iter().enumerate();
        let probe: String = tests
            .map(|(i, name)| format!("#if !__has_include(<{name}>)\nabsent {i}\n#endif\n"))
            .collect();
        fs::write(&probe_path, probe).map_err(|e| format!("write header probe: {e}"))?;
        args.push(probe_path.to_string_lossy().into_owned());
        let output = run_compiler(
            &context.config.compiler,
            &args,
            working_directory,
            &context.config.unit.environment,
            limits(),
        )
        .map_err(|error| format!("preprocess {}: {error}", source.path))?;
        let output = String::from_utf8_lossy(&output.stdout).into_owned();
        let absent = |i: usize| output.lines().any(|line| line == format!("absent {i}"));
        let names = names.iter().enumerate().filter(|(i, _)| absent(*i));
        Ok::<_, String>(names.map(|(_, name)| name.clone()).collect::<BTreeSet<_>>())
    };
    if asked.is_empty() {
        return Ok(asked);
    }
    let mut args = args[..args.len() - 4].to_vec();
    let missing = absent(&asked, args.clone())?;
    if missing.is_empty() {
        return Ok(missing);
    }
    // The same search with the compiler's own system directories. Without a C
    // library there, their lack of a header says nothing.
    let click_root = &context.click_headers.root_text;
    let own = args.iter().rposition(|arg| arg == click_root);
    let own = own.expect("the capture passes Click's headers");
    args.drain(own - 1..=own);
    args.retain(|arg| arg != "-nostdinc");
    let mut sought = missing.clone();
    sought.insert("stdio.h".into());
    let nowhere = absent(&sought, args)?;
    if nowhere.contains("stdio.h") {
        return refuse(format!(
            "`__has_include` cannot test {}: Click and the project do not have it, and the compiler has no C library headers to look among",
            header_list(&missing)
        ));
    }
    let found: BTreeSet<_> = missing.difference(&nowhere).cloned().collect();
    if !found.is_empty() {
        return refuse(format!(
            "`__has_include` cannot test {}: the compiler's system directories have it, but Click does not supply it",
            header_list(&found)
        ));
    }
    Ok(missing)
}

fn header_list(names: &BTreeSet<String>) -> String {
    let names: Vec<_> = names.iter().map(|name| format!("<{name}>")).collect();
    names.join(", ")
}

#[derive(Debug, Eq, PartialEq)]
enum HeaderTest {
    Named {
        name: String,
        quoted: bool,
        next: bool,
    },
    /// The operand is not written at the test: a macro names the header, or
    /// another name for the operator is defined.
    Unnamed,
}

/// The headers `text` asks `__has_include` for, wherever it says so.
fn header_tests(text: &str) -> Vec<HeaderTest> {
    const OPERATOR: &str = "__has_include";
    let text = text.replace("\\\r\n", "").replace("\\\n", "");
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut tests = Vec::new();
    for (start, _) in text.match_indices(OPERATOR) {
        let (before, rest) = (&text[..start], &text[start + OPERATOR.len()..]);
        let (rest, next) = match rest.strip_prefix("_next") {
            Some(rest) => (rest, true),
            None => (rest, false),
        };
        if before.ends_with(word) || rest.starts_with(word) {
            continue;
        }
        let Some(operand) = rest.trim_start_matches([' ', '\t']).strip_prefix('(') else {
            // `#ifdef __has_include` and `defined(__has_include)` ask GCC
            // about itself.
            let before = before.trim_end_matches([' ', '\t', '(']);
            if !["defined", "ifdef", "ifndef"]
                .iter()
                .any(|test| before.ends_with(test))
            {
                tests.push(HeaderTest::Unnamed);
            }
            continue;
        };
        let operand = operand.trim_start_matches([' ', '\t']);
        let quoted = operand.starts_with('"');
        let named = operand
            .strip_prefix(['<', '"'])
            .and_then(|rest| rest.split_once(if quoted { '"' } else { '>' }))
            .filter(|(name, _)| !name.contains('\n'));
        tests.push(match named {
            Some((name, _)) => HeaderTest::Named {
                name: name.to_string(),
                quoted,
                next,
            },
            None => HeaderTest::Unnamed,
        });
    }
    tests
}

/// Project the recorded paths under a project or external unit root.
fn relative_dependencies(
    dependencies: &BTreeMap<String, String>,
    root: Option<&Path>,
) -> BTreeMap<String, String> {
    let Some(root) = root else {
        return BTreeMap::new();
    };
    dependencies
        .iter()
        .filter_map(|(path, digest)| {
            Path::new(path)
                .strip_prefix(root)
                .ok()
                .map(|relative| (relative.to_string_lossy().into_owned(), digest.clone()))
        })
        .collect()
}

fn validate_locked_source(
    source: &UnitSource,
    locked: &LockedSource,
    config: &Config<'_>,
    lock: &Lock,
    header_digests: &mut Option<BTreeMap<&'static str, String>>,
) -> Result<(), String> {
    if locked.logical_source != source.path
        || locked.path != source.path
        || locked.args != source.args
        || locked.functions != source.functions
        || locked.artifact != source.artifact
    {
        return Err(format!(
            "lock source entry for {} does not match config",
            source.path
        ));
    }
    let source_path = resolve_source(config, &source.path)?;
    if file_digest(&source_path)? != locked.source_sha256 {
        return Err(format!(
            "source `{}` differs from its import lock",
            source_path.display()
        ));
    }
    let projected = relative_dependencies(
        &locked.dependencies,
        Some(Path::new(&lock.config_directory)),
    );
    if projected != locked.local_dependencies {
        return Err("local dependency inventory differs from the import lock".into());
    }
    let unit_projected = relative_dependencies(
        &locked.dependencies,
        lock.unit_directory.as_deref().map(Path::new),
    );
    if unit_projected != locked.unit_dependencies {
        return Err("unit dependency inventory differs from the import lock".into());
    }
    let unit_root = config.unit_directory.as_deref();
    for (base, inventory) in [
        (Some(config.config_directory), &locked.local_dependencies),
        (unit_root, &locked.unit_dependencies),
    ] {
        for (relative, expected) in inventory {
            let Some(base) = base else {
                return Err("import lock unit root does not match the project".into());
            };
            let relative = Path::new(relative);
            if relative
                .components()
                .any(|component| !matches!(component, std::path::Component::Normal(_)))
            {
                return Err("import lock has an invalid local dependency path".into());
            }
            let path = base.join(relative);
            reject_symlink_components(&path)?;
            if file_digest(&path)? != *expected {
                return Err(format!(
                    "local dependency `{}` differs from its import lock",
                    path.display()
                ));
            }
        }
    }
    for (recorded, base) in [
        (
            Some(lock.config_directory.as_str()),
            Some(config.config_directory),
        ),
        (lock.unit_directory.as_deref(), unit_root),
    ] {
        let linked = relative_dependencies(&locked.linked_headers, recorded.map(Path::new));
        for (opened, expected) in linked {
            let base = base.ok_or("import lock unit root does not match the project")?;
            if file_digest(&base.join(&opened))? != expected {
                return Err(format!(
                    "`{opened}` differs from the header its import lock recorded through a symbolic link"
                ));
            }
        }
    }
    if !locked.click_headers.is_empty() {
        let current = header_digests
            .get_or_insert_with(|| system_headers::modeled_header_digests(config.unit.target));
        for (name, digest) in &locked.click_headers {
            if current.get(name.as_str()) != Some(digest) {
                return Err(format!(
                    "Click's <{name}> changed since the import lock for `{}` was prepared; run `click capture` to prepare it again",
                    source.path
                ));
            }
        }
    }
    Ok(())
}

/// The arguments every compilation for `target` at `optimization` carries.
/// An optimizing build keeps `-fno-strict-aliasing`: the strict-aliasing check
/// does not see effective types a callee or `memcpy` writes
/// (`design/effective-types.md`).
fn fixed_args(target: CTarget, optimization: COptimization) -> Vec<String> {
    let standard = match target {
        CTarget::X86_64LinuxKernel => "-std=gnu11",
        CTarget::X86_64LinuxUserspace => "-std=c11",
    };
    // Plain `char`'s signedness is fixed explicitly, so the compiler and the
    // verifier agree on it whatever the compiler's own default.
    let plain_char = match target.plain_char() {
        super::target::PlainChar::Unsigned => "-funsigned-char",
        super::target::PlainChar::Signed => "-fsigned-char",
    };
    let mut args = vec![
        standard.into(),
        "-m64".into(),
        plain_char.into(),
        "-nostdinc".into(),
    ];
    if target == CTarget::X86_64LinuxUserspace {
        args.extend(["-pthread".into(), "-D_POSIX_C_SOURCE=200809L".into()]);
    }
    args.push(optimization.flag().into());
    if optimization.optimizes() {
        args.push("-fno-strict-aliasing".into());
    }
    args
}
fn parse_dependencies(
    bytes: &[u8],
    source: &Path,
    cwd: &str,
    roots: &[PathBuf],
    exclusions: &BTreeSet<PathBuf>,
    click_headers: &ClickHeaderDir,
) -> Result<[BTreeMap<String, String>; 3], String> {
    let text =
        std::str::from_utf8(bytes).map_err(|e| format!("dependency output is not UTF-8: {e}"))?;
    let mut tokens = dep_tokens(text)?;
    if tokens.is_empty() {
        return Err("malformed compiler dependency output".into());
    }
    tokens.remove(0);
    let canonical_source = fs::canonicalize(source)
        .map_err(|e| format!("canonicalize source {}: {e}", source.display()))?;
    let mut result = BTreeMap::new();
    let mut opened_click_headers = BTreeMap::new();
    let mut linked_headers = BTreeMap::new();
    for token in tokens {
        let path = absolute_path(Path::new(&token), Path::new(cwd))?;
        let canonical = fs::canonicalize(&path)
            .map_err(|e| format!("canonicalize compiler dependency {}: {e}", path.display()))?;
        if canonical == canonical_source {
            continue;
        }
        if let Ok(relative) = canonical.strip_prefix(&click_headers.root) {
            let name = relative.to_string_lossy();
            let Some((&name, HeaderKind::Modeled)) = click_headers.kinds.get_key_value(&*name)
            else {
                return Err(format!(
                    "compiler opened `{name}` from Click's system headers, which is not a modeled header"
                ));
            };
            opened_click_headers.insert(name.to_string(), file_digest(&canonical)?);
            continue;
        }
        if !root_contains(roots, &canonical) {
            return Err(format!(
                "dependency {} is outside the declared input roots",
                path.display()
            ));
        }
        if exclusions.contains(&canonical) {
            return Err(format!(
                "dependency {} overlaps an owned output",
                path.display()
            ));
        }
        if result.len() >= MAX_DEPENDENCIES {
            return Err("dependency inventory exceeds bound".into());
        }
        // The input roots themselves are never symbolic links.
        if path.ancestors().any(Path::is_symlink) {
            linked_headers.insert(
                path.to_string_lossy().into_owned(),
                file_digest(&canonical)?,
            );
        }
        let key = canonical.to_string_lossy().into_owned();
        if let std::collections::btree_map::Entry::Vacant(entry) = result.entry(key) {
            entry.insert(file_digest(&path)?);
        }
    }
    Ok([result, opened_click_headers, linked_headers])
}

/// Writes Click's system headers for `target` to a fresh private directory.
fn materialize_click_headers(target: CTarget) -> Result<ClickHeaderDir, String> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|e| format!("clock: {e}"))?
        .as_nanos();
    let created = std::env::temp_dir().join(format!(
        "click-import-headers-{}-{nanos}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    fs::create_dir(&created).map_err(|e| format!("create Click's system header directory: {e}"))?;
    let root = match fs::canonicalize(&created) {
        Ok(root) => root,
        Err(error) => {
            let _ = fs::remove_dir_all(&created);
            return Err(format!("resolve Click's system header directory: {error}"));
        }
    };
    let root_text = root.to_string_lossy().into_owned();
    let mut dir = ClickHeaderDir {
        root,
        root_text,
        kinds: BTreeMap::new(),
        catalog_sha256: system_headers::catalog_digest(target),
    };
    // Line markers name these files; a plain path is spelled the same in
    // every marker, so it can be replaced exactly.
    if !dir
        .root_text
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'.' | b'_' | b'-'))
    {
        return Err(format!(
            "temporary directory `{}` must be a plain path to hold Click's system headers",
            dir.root_text
        ));
    }
    for header in system_headers::compiler_import_headers(target) {
        let path = dir.root.join(header.name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("write Click's system headers: {e}"))?;
        }
        fs::write(&path, header.text.as_bytes())
            .map_err(|e| format!("write Click's system headers: {e}"))?;
        dir.kinds.insert(header.name, header.kind);
    }
    Ok(dir)
}

/// Renames Click's header files in the artifact's line markers from their
/// temporary path to `<header>`, so the artifact does not depend on where the
/// headers were written.
fn rewrite_click_header_markers(
    artifact: Vec<u8>,
    headers: &ClickHeaderDir,
) -> Result<Vec<u8>, String> {
    let needle = format!("\"{}/", headers.root_text);
    let Ok(text) = std::str::from_utf8(&artifact) else {
        if artifact
            .windows(headers.root_text.len())
            .any(|window| window == headers.root_text.as_bytes())
        {
            return Err("compiler output that names Click's system headers is not UTF-8".into());
        }
        return Ok(artifact);
    };
    if !text.contains(headers.root_text.as_str()) {
        return Ok(artifact);
    }
    let mut output = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let marker =
            line.starts_with("# ") && line[2..].bytes().next().is_some_and(|b| b.is_ascii_digit());
        if let Some(start) = line.find(&needle).filter(|_| marker) {
            let after = &line[start + needle.len()..];
            let end = after
                .find('"')
                .ok_or("unterminated line marker naming Click's system headers")?;
            let name = &after[..end];
            if headers.kinds.get(name) != Some(&HeaderKind::Modeled) {
                return Err(format!(
                    "compiler output names `{name}` from Click's system headers, which is not a modeled header"
                ));
            }
            output.push_str(&line[..start]);
            output.push_str(&format!("\"<{name}>\""));
            output.push_str(&after[end + 1..]);
        } else {
            output.push_str(line);
        }
    }
    if output.contains(headers.root_text.as_str()) {
        return Err(
            "compiler output names Click's temporary system header directory outside a line marker"
                .into(),
        );
    }
    Ok(output.into_bytes())
}

/// A compiler diagnostic with Click's temporary header directory named as
/// `<click>`, and, for a missing header, which system headers Click supplies.
fn explain_compiler_diagnostic(
    diagnostic: &str,
    headers: &ClickHeaderDir,
    config: &Config<'_>,
) -> String {
    let mut message = diagnostic.replace(&format!("{}/", headers.root_text), "<click>/");
    if message.contains("No such file or directory") {
        let target = config.unit.target;
        message.push_str(&format!(
            "\nnote: the system headers Click supplies for {} are <{}>; see {}. Project headers are found through -iquote, -I, and -isystem directories",
            target.name(),
            system_headers::modeled_header_names(target)
                .iter()
                .filter(|name| headers.kinds.get(*name) == Some(&HeaderKind::Modeled))
                .copied()
                .collect::<Vec<_>>()
                .join(">, <"),
            system_headers::COVERAGE_REFERENCE
        ));
    }
    message
}

fn dep_tokens(text: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut current = String::new();
    let mut escaped = false;
    let mut saw_colon = false;
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if escaped {
            if c != '\n' {
                current.push(c);
            }
            escaped = false;
            continue;
        }
        match c {
            '\\' => escaped = true,
            '$' if chars.peek() == Some(&'$') => {
                current.push('$');
                chars.next();
            }
            ':' if !saw_colon => {
                if !current.is_empty() {
                    out.push(std::mem::take(&mut current));
                }
                saw_colon = true;
            }
            c if c.is_whitespace() => {
                if !current.is_empty() {
                    out.push(std::mem::take(&mut current));
                }
            }
            c => current.push(c),
        }
    }
    if escaped {
        return Err("unterminated escape in dependency output".into());
    }
    if !current.is_empty() {
        out.push(current);
    }
    if !saw_colon {
        return Err("malformed compiler dependency output".into());
    }
    Ok(out)
}

fn validate_config(config: &Config<'_>, use_for: ConfigUse) -> Result<(), String> {
    if matches!(use_for, ConfigUse::Prepare) {
        let meta = fs::metadata(&config.compiler)
            .map_err(|e| format!("compiler {}: {e}", config.compiler.display()))?;
        if !meta.is_file() {
            return Err("compiler path is not a regular file".into());
        }
    }
    for (key, value) in &config.unit.environment {
        let allowed = match key.as_str() {
            "PATH" => value == "/usr/bin:/bin",
            "LC_ALL" | "LANG" => matches!(value.as_str(), "C" | "POSIX"),
            "SOURCE_DATE_EPOCH" => {
                value.bytes().all(|b| b.is_ascii_digit()) && value.parse::<u64>().is_ok()
            }
            _ => false,
        };
        if !allowed {
            return Err(format!(
                "environment variable `{key}` or its value is not allowlisted for C capture"
            ));
        }
    }
    let profile = config
        .unit
        .option_profile
        .as_deref()
        .map(|name| OptionProfile::named(name, config.unit.target))
        .transpose()?;
    if config.unit.sources.is_empty() || config.unit.sources.len() > MAX_SOURCES {
        return Err("import source count is outside bounds".into());
    }
    let mut logical = HashSet::new();
    let mut paths = BTreeSet::new();
    let mut artifacts = BTreeSet::new();
    let config_identity = path_identity(&config.unit.project_file)?;
    reject_symlink_components(&config.unit.lock_path)?;
    let lock_identity = path_identity(&config.unit.lock_path)?;
    for source in &config.unit.sources {
        if source.path.is_empty() || source.artifact.is_empty() {
            return Err("source logical_source, path, and artifact must be non-empty".into());
        }
        if !logical.insert(&source.path) {
            return Err(format!("duplicate logical source {}", source.path));
        }
        validate_source_args(source, config, profile)?;
        if let Some(projection) = &source.projection
            && projection != super::projection::DEPENDENCY_CLOSURE
        {
            return Err(format!(
                "unsupported import projection `{projection}`; only `{}` is supported",
                super::projection::DEPENDENCY_CLOSURE
            ));
        }
        let mut function_names = HashSet::new();
        for name in &source.functions {
            if !super::projection::valid_function_root(name) {
                return Err(format!(
                    "source `{}`: invalid C function root `{name}`",
                    source.path
                ));
            }
            if !function_names.insert(name) {
                return Err(format!(
                    "source `{}`: duplicate C function root `{name}`",
                    source.path
                ));
            }
        }
        let path = resolve_source(config, &source.path)?;
        let artifact = resolve_artifact(config, &source.artifact)?;
        reject_symlink_components(&artifact)?;
        let source_identity_path = path_identity(&path)?;
        let artifact_identity = path_identity(&artifact)?;
        if !paths.insert(source_identity_path.clone()) {
            return Err(format!("duplicate source path {}", path.display()));
        }
        if !artifacts.insert(artifact_identity.clone()) {
            return Err(format!("duplicate artifact path {}", artifact.display()));
        }
        if source_identity_path == artifact_identity
            || source_identity_path == lock_identity
            || artifact_identity == lock_identity
            || source_identity_path == config_identity
            || artifact_identity == config_identity
        {
            return Err("source, artifact, config, and lock paths must not overlap".into());
        }
    }
    if paths.iter().any(|path| artifacts.contains(path)) {
        return Err("a source path overlaps an artifact path".into());
    }
    Ok(())
}

fn validate_source_args(
    source: &UnitSource,
    config: &Config<'_>,
    profile: Option<&OptionProfile>,
) -> Result<(), String> {
    crate::languages::compiler_process::check_operand(&source.path)?;
    if has_switch(&source.args, "-fvisibility=hidden")
        && !source.functions.iter().any(|name| !name.contains(':'))
    {
        return Err(format!(
            "source `{}`: `-fvisibility=hidden` requires explicit function roots",
            source.path
        ));
    }
    validate_args(
        &source.args,
        config.unit.target,
        config.unit.optimization,
        profile,
    )
    .map_err(|error| format!("source `{}`: {error}", source.path))
}

fn validate_args(
    args: &[String],
    target: CTarget,
    optimization: COptimization,
    profile: Option<&OptionProfile>,
) -> Result<(), String> {
    if args.len() > MAX_ARGUMENTS
        || args.iter().map(String::len).sum::<usize>() > MAX_ARGUMENT_BYTES
    {
        return Err("compiler argument list exceeds bounds".into());
    }
    let mut profile_args = fixed_args(target, optimization);
    let c89 = target == CTarget::X86_64LinuxUserspace && has_switch(args, "-std=c89");
    if c89 {
        if has_switch(args, "-std=c11") {
            return Err("conflicting C standard flags `-std=c89` and `-std=c11`".into());
        }
        profile_args.extend([
            "-std=c89".into(),
            "-fPIC".into(),
            "-fstack-protector-strong".into(),
        ]);
        if optimization == COptimization::O0 {
            profile_args.push("-fvisibility=hidden".into());
        }
    }
    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg.is_empty() || arg.contains('\0') {
            return Err("compiler argument is empty or contains NUL".into());
        }
        if matches!(arg.as_str(), "-x" | "-E" | "-MD" | "-MF" | "-c" | "-o")
            || arg.starts_with('@')
            || arg.starts_with("-fplugin")
            || arg.starts_with("-specs")
            || arg == "-B"
            || arg == "-wrapper"
            || arg.starts_with("-Wa,")
            || arg.starts_with("-Wl,")
        {
            return Err(format!("unsupported compiler argument {} `{arg}`", i + 1));
        }
        if profile_args.contains(arg) || profile.is_some_and(|profile| profile.accepts(arg)) {
            i += 1;
            continue;
        }
        if arg.starts_with("-O") {
            return Err(format!(
                "compiler argument {} `{arg}` names an optimization level; the project verifies \
                 its units at `{}`, set by `optimization` in `click.project.json`",
                i + 1,
                optimization.flag()
            ));
        }
        let separate = matches!(
            arg.as_str(),
            "-D" | "-U" | "-I" | "-iquote" | "-isystem" | "-include"
        );
        let prefix = arg.starts_with("-D")
            || arg.starts_with("-U")
            || arg.starts_with("-I")
            || arg.starts_with("-iquote")
            || arg.starts_with("-isystem")
            || arg.starts_with("-include");
        if !prefix {
            return Err(match profile {
                None => format!(
                    "unsupported compiler argument {} `{arg}`; only -D/-U/-I/-iquote/-isystem/-include are supported",
                    i + 1
                ),
                Some(profile) => format!(
                    "unsupported compiler argument {} `{arg}`; option profile `{}` accepts only its listed spellings beside -D/-U/-I/-iquote/-isystem/-include",
                    i + 1,
                    profile.name
                ),
            });
        }
        if !separate
            && ((arg.starts_with("-isystem") && arg.len() == 8)
                || (arg.starts_with("-include") && arg.len() == 8)
                || (!arg.starts_with("-isystem") && !arg.starts_with("-include") && arg.len() == 2))
        {
            return Err(format!("missing value after `{arg}`"));
        }
        if separate {
            i += 1;
            if i == args.len() || args[i].is_empty() || args[i].contains('\0') {
                return Err(format!("missing value after `{arg}`"));
            }
            crate::languages::compiler_process::check_operand(&args[i])?;
            if matches!(arg.as_str(), "-D" | "-U") {
                reject_profile_define(&args[i], target, c89)?;
            }
        } else if arg.starts_with("-D") || arg.starts_with("-U") {
            reject_profile_define(&arg[2..], target, c89)?;
        }
        i += 1;
    }
    if let Some(profile) = profile {
        profile.check_vector(args)?;
    }
    Ok(())
}

fn reject_profile_define(value: &str, target: CTarget, c89: bool) -> Result<(), String> {
    let name = value.split(['=', '(']).next().unwrap_or(value).trim();
    if target == CTarget::X86_64LinuxUserspace
        && matches!(
            name,
            "__KERNEL__" | "__STDC__" | "__STDC_VERSION__" | "__STRICT_ANSI__"
        )
        || (!c89
            && target == CTarget::X86_64LinuxUserspace
            && matches!(name, "_POSIX_C_SOURCE" | "_REENTRANT"))
    {
        return Err(format!("cannot override user-space profile macro {name}"));
    }
    if name.starts_with("__SIZEOF_")
        || name.starts_with("__ORDER_")
        || matches!(
            name,
            "__x86_64__" | "__LP64__" | "__CHAR_UNSIGNED__" | "__CHAR_BIT__" | "__BYTE_ORDER__"
        )
    {
        return Err(format!("cannot override compiler ABI macro {name}"));
    }
    if matches!(name, "__OPTIMIZE__" | "__NO_INLINE__") {
        return Err(format!(
            "cannot override optimization macro {name}; set `optimization` in `click.project.json`"
        ));
    }
    Ok(())
}

fn explicit_roots(config: &Config<'_>) -> Result<Vec<PathBuf>, String> {
    let mut roots = BTreeSet::new();
    roots.insert(PathBuf::from(&config.working_directory));
    roots.insert(config.unit.project_file.clone());
    for source in &config.unit.sources {
        let source_path = resolve_source(config, &source.path)?;
        roots.insert(
            source_path
                .parent()
                .ok_or("source has no parent directory")?
                .to_path_buf(),
        );
        let mut i = 0;
        while i < source.args.len() {
            let arg = &source.args[i];
            let (kind, value) =
                if matches!(arg.as_str(), "-I" | "-iquote" | "-isystem" | "-include") {
                    i += 1;
                    if i == source.args.len() {
                        return Err(format!("missing value after {arg}"));
                    }
                    (arg.as_str(), source.args[i].as_str())
                } else if let Some(v) = arg.strip_prefix("-isystem") {
                    ("-isystem", v)
                } else if let Some(v) = arg.strip_prefix("-iquote") {
                    ("-iquote", v)
                } else if let Some(v) = arg.strip_prefix("-include") {
                    ("-include", v)
                } else if let Some(v) = arg.strip_prefix("-I") {
                    ("-I", v)
                } else {
                    i += 1;
                    continue;
                };
            let path = absolute_path(Path::new(value), Path::new(&config.working_directory))?;
            if kind == "-include" {
                roots.insert(path.parent().unwrap_or(Path::new("/")).to_path_buf());
            } else {
                roots.insert(path);
            }
            i += 1;
        }
    }
    Ok(roots.into_iter().collect())
}

fn canonicalize_roots(roots: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut canonical = BTreeSet::new();
    for root in roots {
        reject_symlink_components(root)?;
        let path = match fs::canonicalize(root) {
            Ok(path) => path,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => root.clone(),
            Err(error) => {
                return Err(format!(
                    "canonicalize input root {}: {error}",
                    root.display()
                ));
            }
        };
        canonical.insert(path);
    }
    Ok(canonical.into_iter().collect())
}

fn output_exclusions(config: &Config<'_>) -> Result<BTreeSet<PathBuf>, String> {
    let mut result = BTreeSet::new();
    result.insert(path_identity(
        &config
            .config_directory
            .join(crate::project::ARTIFACT_DIRECTORY),
    )?);
    result.insert(path_identity(&config.unit.lock_path)?);
    for source in &config.unit.sources {
        result.insert(path_identity(&resolve_artifact(config, &source.artifact)?)?);
    }
    Ok(result)
}

fn inventory_roots(
    roots: &[PathBuf],
    exclusions: &BTreeSet<PathBuf>,
) -> Result<SourceRootInventory, String> {
    let mut entries = BTreeMap::new();
    let mut bytes = 0;
    let mut roots = roots.to_vec();
    roots.sort();
    let selected = prune_roots(roots);
    for root in selected {
        program_point_path(&root, exclusions, &mut entries, &mut bytes, 0)?;
    }
    Ok(SourceRootInventory { entries, bytes })
}

fn program_point_path(
    path: &Path,
    exclusions: &BTreeSet<PathBuf>,
    entries: &mut BTreeMap<String, FileState>,
    bytes: &mut u64,
    depth: usize,
) -> Result<(), String> {
    check_cancelled()?;
    if depth > 128 || entries.len() >= MAX_ROOT_ENTRIES {
        return Err("input root inventory exceeds depth or entry bound".into());
    }
    if exclusions.contains(path) {
        return Ok(());
    }
    let metadata = match fs::symlink_metadata(path) {
        Ok(x) => x,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            entries.insert(
                path.to_string_lossy().into_owned(),
                FileState {
                    kind: 0,
                    len: 0,
                    modified: 0,
                    changed: 0,
                    inode: 0,
                    content_sha256: String::new(),
                },
            );
            return Ok(());
        }
        Err(e) => return Err(format!("stat input root {}: {e}", path.display())),
    };
    if metadata.is_file() && metadata.len() > MAX_ROOT_BYTES.saturating_sub(*bytes) {
        return Err("input root inventory exceeds byte bound".into());
    }
    let state = file_state(path, &metadata)?;
    *bytes = bytes.saturating_add(state.len);
    if entries.len() >= MAX_ROOT_ENTRIES {
        return Err("input root inventory exceeds entry bound".into());
    }
    if *bytes > MAX_ROOT_BYTES {
        return Err("input root inventory exceeds byte bound".into());
    }
    entries.insert(path.to_string_lossy().into_owned(), state);
    if metadata.is_dir() {
        let mut children = fs::read_dir(path)
            .map_err(|e| format!("read input root {}: {e}", path.display()))?
            .take(MAX_ROOT_ENTRIES.saturating_sub(entries.len()) + 1)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("read input root {}: {e}", path.display()))?;
        if children.len() > MAX_ROOT_ENTRIES.saturating_sub(entries.len()) {
            return Err("input root inventory exceeds entry bound".into());
        }
        children.sort_by_key(|x| x.file_name());
        for child in children {
            program_point_path(&child.path(), exclusions, entries, bytes, depth + 1)?;
        }
    }
    Ok(())
}

fn file_state(path: &Path, metadata: &fs::Metadata) -> Result<FileState, String> {
    let kind = if metadata.is_dir() {
        2
    } else if metadata.is_file() {
        1
    } else {
        3
    };
    let content_sha256 = if metadata.is_file() {
        file_digest(path)?
    } else if metadata.file_type().is_symlink() {
        hex_digest(
            fs::read_link(path)
                .map_err(|e| format!("read link {}: {e}", path.display()))?
                .to_string_lossy()
                .as_bytes(),
        )
    } else {
        String::new()
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(FileState {
            kind,
            len: metadata.len(),
            modified: (metadata.mtime() as i128 * 1_000_000_000 + metadata.mtime_nsec() as i128)
                as u128,
            changed: (metadata.ctime() as i128 * 1_000_000_000 + metadata.ctime_nsec() as i128)
                as u128,
            inode: metadata.ino(),
            content_sha256,
        })
    }
    #[cfg(not(unix))]
    {
        Ok(FileState {
            kind,
            len: metadata.len(),
            modified: metadata
                .modified()
                .ok()
                .and_then(|x| x.duration_since(std::time::UNIX_EPOCH).ok())
                .map_or(0, |x| x.as_nanos()),
            changed: 0,
            inode: 0,
            content_sha256,
        })
    }
}

fn verify_roots(context: &Context<'_>) -> Result<(), String> {
    let after = inventory_roots(&context.roots, &context.exclusions)?;
    if after != context.before {
        return Err(
            "compiler input roots changed while preprocessing; retry after quiescing the build"
                .into(),
        );
    }
    let (toolchain, generation) = discover_toolchain(context.config)?;
    if toolchain != context.toolchain || generation != context.toolchain_generation {
        return Err(
            "compiler toolchain changed while preprocessing; retry after quiescing the build"
                .into(),
        );
    }
    Ok(())
}

fn discover_toolchain(
    config: &Config<'_>,
) -> Result<(ToolchainIdentity, BTreeMap<String, FileState>), String> {
    let driver_state = regular_file_state(&config.compiler)?;
    let driver_sha256 = driver_state.content_sha256.clone();
    let cc1 = query_compiler(config, "-print-prog-name=cc1")?;
    let cc1_path = absolute_path(Path::new(cc1.trim()), Path::new(&config.working_directory))?;
    if !cc1_path.is_file() {
        return Err(format!(
            "compiler did not identify a usable cc1: {}",
            cc1.trim()
        ));
    }
    let cc1_state = regular_file_state(&cc1_path)?;
    let mut generation = BTreeMap::new();
    generation.insert(
        config.compiler.to_string_lossy().into_owned(),
        driver_state.clone(),
    );
    generation.insert(cc1_path.to_string_lossy().into_owned(), cc1_state.clone());
    let include = query_compiler(config, "-print-file-name=include")?;
    let include = absolute_path(
        Path::new(include.trim()),
        Path::new(&config.working_directory),
    )?;
    let mut resource_files = BTreeMap::new();
    if include.is_dir() {
        for (path, state) in inventory_roots(&[include], &BTreeSet::new())?.entries {
            if state.kind == 1 {
                resource_files.insert(path.clone(), state.content_sha256.clone());
            }
            generation.insert(path, state);
        }
    }
    let specs = query_compiler(config, "-print-file-name=specs")?;
    let specs_path = if specs.trim() == "specs" || specs.trim().is_empty() {
        None
    } else {
        Some(
            absolute_path(
                Path::new(specs.trim()),
                Path::new(&config.working_directory),
            )?
            .to_string_lossy()
            .into_owned(),
        )
    };
    let specs_sha256 = specs_path
        .as_ref()
        .map(|x| file_digest(Path::new(x)))
        .transpose()?;
    if specs_path.is_some() {
        return Err(
            "active GCC specs files are unsupported; use the default toolchain specs".into(),
        );
    }
    let abi_probe_sha256 = abi_probe(config)?;
    if regular_file_state(&config.compiler)? != driver_state
        || regular_file_state(&cc1_path)? != cc1_state
    {
        return Err("compiler toolchain changed while identifying it".into());
    }
    Ok((
        ToolchainIdentity {
            driver_sha256,
            cc1_path: cc1_path.to_string_lossy().into_owned(),
            cc1_sha256: cc1_state.content_sha256,
            resource_files,
            specs_path,
            specs_sha256,
            abi_probe_sha256,
        },
        generation,
    ))
}

fn regular_file_state(path: &Path) -> Result<FileState, String> {
    let metadata = fs::metadata(path).map_err(|e| format!("stat compiler input: {e}"))?;
    if !metadata.is_file() {
        return Err("compiler input is not a regular file".into());
    }
    file_state(path, &metadata)
}

fn query_compiler(config: &Config<'_>, arg: &str) -> Result<String, String> {
    let output = run_compiler(
        &config.compiler,
        &[arg.into()],
        Path::new(&config.working_directory),
        &config.unit.environment,
        limits(),
    )?;
    if !output.stderr.is_empty() {
        return Err(format!(
            "compiler identity query diagnostics: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8(output.stdout)
        .map_err(|e| format!("compiler identity query was not UTF-8: {e}"))
}
fn abi_probe(config: &Config<'_>) -> Result<String, String> {
    let path = unique_temp_path("click-import-abi", ".c")?;
    let _cleanup = RemoveFile(path.clone());
    write_file_atomically(&path, b"int click_import_abi_probe;\n")?;
    let mut args = fixed_args(config.unit.target, config.unit.optimization);
    args.extend([
        "-dM".into(),
        "-E".into(),
        "-x".into(),
        "c".into(),
        path.to_string_lossy().into_owned(),
    ]);
    let output = run_compiler(
        &config.compiler,
        &args,
        Path::new(&config.working_directory),
        &config.unit.environment,
        limits(),
    );
    let _ = fs::remove_file(&path);
    let output = output?;
    let macros = String::from_utf8(output.stdout)
        .map_err(|e| format!("ABI probe output was not UTF-8: {e}"))?;
    // Plain `char` is unsigned exactly when the compiler defines
    // `__CHAR_UNSIGNED__`; the probe checks it matches the target's.
    let char_unsigned = macros
        .lines()
        .any(|line| line.trim() == "#define __CHAR_UNSIGNED__ 1");
    if char_unsigned != (config.unit.target.plain_char() == super::target::PlainChar::Unsigned) {
        return Err(format!(
            "compiler ABI probe found plain `char` {}, but target `{}` gives it {}",
            if char_unsigned { "unsigned" } else { "signed" },
            config.unit.target.name(),
            if char_unsigned { "signed" } else { "unsigned" },
        ));
    }
    for expected in [
        "#define __x86_64__ 1",
        "#define __LP64__ 1",
        "#define __CHAR_BIT__ 8",
        "#define __SIZEOF_SHORT__ 2",
        "#define __SIZEOF_INT__ 4",
        "#define __SIZEOF_LONG__ 8",
        "#define __SIZEOF_LONG_LONG__ 8",
        "#define __SIZEOF_POINTER__ 8",
        "#define __BYTE_ORDER__ __ORDER_LITTLE_ENDIAN__",
    ] {
        if !macros.lines().any(|line| line.trim() == expected) {
            return Err(format!("compiler ABI probe did not establish {expected}"));
        }
    }
    if config.unit.target == CTarget::X86_64LinuxUserspace {
        for expected in [
            "#define __STDC_VERSION__ 201112L",
            "#define __STRICT_ANSI__ 1",
            "#define _POSIX_C_SOURCE 200809L",
            "#define _REENTRANT 1",
        ] {
            if !macros.lines().any(|line| line.trim() == expected) {
                return Err(format!(
                    "compiler user-space probe did not establish {expected}"
                ));
            }
        }
        if macros
            .lines()
            .any(|line| line.starts_with("#define __KERNEL__ "))
        {
            return Err("compiler user-space probe unexpectedly defines __KERNEL__".into());
        }
    }
    Ok(hex_digest(macros.as_bytes()))
}

fn resolve_source(config: &Config<'_>, path: &str) -> Result<PathBuf, String> {
    absolute_path(Path::new(path), Path::new(&config.working_directory))
}
fn resolve_artifact(config: &Config<'_>, path: &str) -> Result<PathBuf, String> {
    absolute_path(Path::new(path), config.config_directory)
}
// Root aliases could change while their canonical target state stayed
// fixed. This first profile rejects them, including symlinks before `..`.
fn reject_symlink_components(path: &Path) -> Result<(), String> {
    let mut prefix = PathBuf::new();
    for component in path.components() {
        prefix.push(component.as_os_str());
        match fs::symlink_metadata(&prefix) {
            Ok(metadata) if metadata.file_type().is_symlink() => {
                return Err(format!(
                    "symlinked import roots or outputs are unsupported: {}",
                    prefix.display()
                ));
            }
            Ok(_) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(format!("inspect import path: {error}")),
        }
    }
    Ok(())
}

fn absolute_path(path: &Path, base: &Path) -> Result<PathBuf, String> {
    if path.as_os_str().is_empty() {
        return Err("empty path".into());
    }
    let base = if base.is_absolute() {
        base.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| format!("resolve current directory: {e}"))?
            .join(base)
    };
    let joined = if path.is_absolute() {
        path.to_path_buf()
    } else {
        base.join(path)
    };
    // Preserve `..` for the filesystem: collapsing it lexically changes the
    // meaning of paths that cross a symlink. The compiler receives source.path
    // verbatim; absolute paths here are used for validation only.
    Ok(joined)
}

fn limits() -> CompilerLimits {
    CompilerLimits {
        timeout: Duration::from_secs(30),
        max_stdout_bytes: MAX_ARTIFACT_BYTES,
        max_stderr_bytes: 2 << 20,
    }
}
fn invocation_digest(
    target: CTarget,
    optimization: COptimization,
    compiler_path: &str,
    working_directory: &str,
    environment: &BTreeMap<String, String>,
    toolchain: &ToolchainIdentity,
) -> String {
    let mut bytes = serde_json::to_vec(&(
        target.name(),
        compiler_path,
        working_directory,
        environment,
        toolchain,
    ))
    .expect("identity serializes");
    bytes.extend_from_slice(fixed_args(target, optimization).join("\0").as_bytes());
    hex_digest(&bytes)
}
fn unique_temp_path(prefix: &str, suffix: &str) -> Result<PathBuf, String> {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|e| format!("clock: {e}"))?
        .as_nanos();
    let path =
        std::env::temp_dir().join(format!("{prefix}-{}-{nanos}{suffix}", std::process::id()));
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .map_err(|e| format!("reserve temporary compiler input: {e}"))?;
    Ok(path)
}
fn validate_lock_shape<'a>(
    lock: &'a Lock,
    config: &Config<'_>,
) -> Result<BTreeMap<&'a str, &'a LockedSource>, String> {
    if lock.target != CTarget::TRIPLE || lock.mode != config.unit.target.mode() {
        return Err(format!(
            "the import lock was not prepared for target {}; run `click capture` to prepare it again",
            config.unit.target.name()
        ));
    }
    if lock.schema != LOCK_SCHEMA || lock.click_header_catalog_sha256.is_none() {
        return Err("import lock schema or target does not match config".into());
    }
    let mut by_name = BTreeMap::new();
    for source in &lock.sources {
        if by_name
            .insert(source.logical_source.as_str(), source)
            .is_some()
        {
            return Err(format!("duplicate lock source {}", source.logical_source));
        }
    }
    Ok(by_name)
}
fn file_digest(path: &Path) -> Result<String, String> {
    let mut file = open_regular(path, "input", Leaf::Follow)?;
    if file.metadata().map_err(|e| e.to_string())?.len() > MAX_ROOT_BYTES {
        return Err("input file exceeds byte bound".into());
    }
    let mut digest = Sha256::new();
    let mut count = 0u64;
    let mut buffer = [0u8; 65536];
    loop {
        check_cancelled()?;
        let n = file
            .read(&mut buffer)
            .map_err(|e| format!("read input: {e}"))?;
        if n == 0 {
            break;
        }
        count += n as u64;
        if count > MAX_ROOT_BYTES {
            return Err("input file exceeds byte bound".into());
        }
        digest.update(&buffer[..n]);
    }
    Ok(format!("{:x}", digest.finalize()))
}

struct RemoveFile(PathBuf);
impl Drop for RemoveFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn charge_artifact_bytes(total: &mut usize, bytes: usize) -> Result<(), String> {
    if bytes > MAX_PROJECT_ARTIFACT_BYTES.saturating_sub(*total) {
        return Err("combined compiler artifacts exceed project byte bound".into());
    }
    *total += bytes;
    Ok(())
}

fn check_cancelled() -> Result<(), String> {
    if crate::instrumentation::deadline_exceeded() {
        Err("compiler import cancelled or exceeded its deadline".into())
    } else {
        Ok(())
    }
}

fn bounded_error(mut message: String) -> String {
    const LIMIT: usize = 16 * 1024;
    if message.len() > LIMIT {
        let mut end = LIMIT - 40;
        while !message.is_char_boundary(end) {
            end -= 1;
        }
        message.truncate(end);
        message.push_str("\n[import diagnostic truncated]");
    }
    message
}

fn root_contains(roots: &[PathBuf], path: &Path) -> bool {
    path.ancestors().any(|ancestor| {
        roots
            .binary_search_by(|root| root.as_path().cmp(ancestor))
            .is_ok()
    })
}

fn prune_roots(roots: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut selected: Vec<PathBuf> = Vec::new();
    for root in roots {
        if selected
            .last()
            .is_none_or(|parent| !root.starts_with(parent))
        {
            selected.push(root);
        }
    }
    selected
}

/// Hand-build the offline lock and return its legacy encoding for the rejection case.
#[cfg(feature = "test-support")]
pub fn external_unit_lock(
    proofs: &Path,
    upstream: &Path,
    header: &[u8],
    source: &[u8],
    artifact: &[u8],
) -> serde_json::Value {
    let project_file = proofs.join(crate::project::FILE_NAME);
    let project = crate::project::Project::load(&project_file).unwrap();
    let unit = project.c_unit("up").unwrap();
    let config = unit_config(&unit, ConfigUse::Load).unwrap();
    let unit_directory = config
        .unit_directory
        .clone()
        .expect("an external unit root");
    assert_eq!(unit_directory, upstream);
    let toolchain = ToolchainIdentity {
        driver_sha256: hex_digest(b"gcc"),
        cc1_path: "/toolchain/not-installed/cc1".to_string(),
        cc1_sha256: hex_digest(b"cc1"),
        resource_files: BTreeMap::new(),
        specs_path: None,
        specs_sha256: None,
        abi_probe_sha256: hex_digest(b"abi"),
    };
    let compiler_path = config.compiler.to_string_lossy().into_owned();
    let invocation_sha256 = invocation_digest(
        config.unit.target,
        config.unit.optimization,
        &compiler_path,
        &config.working_directory,
        &config.unit.environment,
        &toolchain,
    );
    let catalog = system_headers::catalog_digest(CTarget::X86_64LinuxKernel);
    let dependencies = BTreeMap::from([(
        upstream.join("local.h").to_string_lossy().into_owned(),
        hex_digest(header),
    )]);
    let unit_dependencies = BTreeMap::from([("local.h".to_string(), hex_digest(header))]);
    let source_config = &config.unit.sources[0];
    let locked = LockedSource {
        logical_source: source_config.path.clone(),
        path: source_config.path.clone(),
        args: source_config.args.clone(),
        functions: source_config.functions.clone(),
        artifact: source_config.artifact.clone(),
        source_sha256: hex_digest(source),
        artifact_sha256: hex_digest(artifact),
        artifact_bytes: artifact.len(),
        dependencies: dependencies.clone(),
        local_dependencies: BTreeMap::new(),
        unit_dependencies,
        click_headers: BTreeMap::new(),
        absent_headers: BTreeSet::new(),
        linked_headers: BTreeMap::new(),
    };
    let lock = Lock {
        schema: LOCK_SCHEMA,
        config_sha256: config.unit.unit_digest.clone(),
        target: CTarget::TRIPLE.to_string(),
        mode: config.unit.target.mode().to_string(),
        compiler_path,
        working_directory: config.working_directory.clone(),
        config_directory: proofs.to_string_lossy().into_owned(),
        invocation_sha256,
        option_profile: None,
        click_header_catalog_sha256: Some(catalog),
        unit_directory: Some(upstream.to_string_lossy().into_owned()),
        toolchain,
        sources: vec![locked],
    };
    let metadata = serde_json::to_value(&lock).unwrap();
    fs::write(
        proofs.join(crate::project::LOCK_NAME),
        serde_json::to_vec(&serde_json::json!({
            "schema": 1,
            "units": {"up": {"language": "c", "lock": lock_entry(lock)}}
        }))
        .unwrap(),
    )
    .unwrap();
    metadata
}

/// Check the private lock metadata before testing the relocated program.
#[cfg(feature = "test-support")]
pub fn check_relocated_lock(directory: &Path) {
    let project_lock: serde_json::Value =
        serde_json::from_slice(&fs::read(directory.join(crate::project::LOCK_NAME)).unwrap())
            .unwrap();
    let lock = entry_lock(
        &Entry::parse(LANGUAGE, "main", &project_lock["units"]["main"]["lock"]).unwrap(),
    )
    .unwrap();
    assert_ne!(lock.config_directory, directory.to_string_lossy());
    // The program's own headers are its only dependencies: a standard
    // interface such as `<limits.h>` comes from Click, not the platform.
    assert_eq!(
        lock.sources[0]
            .local_dependencies
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["bits.h", "local.h"]
    );
    assert_eq!(
        lock.sources[0].dependencies.len(),
        lock.sources[0].local_dependencies.len()
    );
    #[cfg(target_os = "macos")]
    assert!(
        !Path::new(&lock.toolchain.cc1_path).exists(),
        "the Linux compiler backend must be absent on the Mac verification host"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_ambient_or_executable_compiler_options() {
        assert!(
            validate_args(
                &["-fplugin=evil.so".into()],
                CTarget::SUPPORTED,
                COptimization::O2,
                None
            )
            .is_err()
        );
        assert!(
            validate_args(&["-c".into()], CTarget::SUPPORTED, COptimization::O2, None).is_err()
        );
        assert!(
            validate_args(
                &["@args.rsp".into()],
                CTarget::SUPPORTED,
                COptimization::O2,
                None
            )
            .is_err()
        );
    }

    #[test]
    fn accepts_ordered_profile_arguments() {
        validate_args(
            &[
                "-nostdinc".into(),
                "-m64".into(),
                "-funsigned-char".into(),
                "-std=gnu11".into(),
                "-D".into(),
                "FLAG=1".into(),
                "-Iinclude".into(),
                "-iquote".into(),
                "quoted".into(),
                "-iquotequoted".into(),
                "-isystem".into(),
                "/usr/include".into(),
                "-include".into(),
                "config.h".into(),
            ],
            CTarget::X86_64LinuxKernel,
            COptimization::O2,
            None,
        )
        .unwrap();
    }

    fn args(spellings: &[&str]) -> Vec<String> {
        spellings
            .iter()
            .map(|spelling| spelling.to_string())
            .collect()
    }

    fn kbuild() -> Option<&'static OptionProfile> {
        Some(&super::super::option_profile::LINUX_KBUILD)
    }

    #[test]
    fn kbuild_profile_accepts_each_listed_spelling_only_when_selected() {
        let profile = kbuild().unwrap();
        validate_args(
            &args(profile.accepted()),
            CTarget::X86_64LinuxKernel,
            COptimization::O2,
            kbuild(),
        )
        .unwrap();
        for spelling in profile.accepted() {
            // `-mno-sse` and `-mno-sse2` need the x87 disabled.
            let mut vector = args(&[spelling]);
            vector.extend(args(&profile.requirements(spelling)));
            validate_args(
                &vector,
                CTarget::X86_64LinuxKernel,
                COptimization::O2,
                kbuild(),
            )
            .unwrap_or_else(|error| panic!("{spelling}: {error}"));
            let error = validate_args(&vector, CTarget::X86_64LinuxKernel, COptimization::O2, None)
                .expect_err("profile options need the profile");
            assert!(
                error.contains(&format!("argument 1 `{spelling}`"))
                    && error.contains("only -D/-U/-I/-iquote/-isystem/-include"),
                "{spelling}: {error}"
            );
        }
    }

    #[test]
    fn kbuild_profile_refuses_near_misses_with_a_located_message() {
        // For each accepted family, a different value and an unlisted
        // sibling. Several of these are themselves harmless; the profile is
        // closed, so they are refused until classified.
        for near_miss in [
            // Preprocessing.
            "-fmacro-prefix-map=/=",
            "-ffile-prefix-map=./=",
            "-fdebug-prefix-map=./=",
            // Diagnostics, and the `-W` spellings that pass options on.
            "-Wframe-larger-than=1",
            "-Wimplicit-fallthrough=3",
            "-Werror=vla",
            "-Wno-vla",
            "-Wextra",
            "-Wp,-DX=1",
            "-Wa,--noexecstack",
            "-Wl,-z,now",
            // Source semantics.
            "-fcommon",
            "-fdelete-null-pointer-checks",
            "-fstrict-aliasing",
            "-fstrict-overflow",
            "-fwrapv",
            "-fsigned-char",
            "-fno-short-wchar",
            "-fshort-enums",
            "-fpack-struct",
            "-fstrict-flex-arrays=2",
            "-fstrict-flex-arrays",
            "-ftrivial-auto-var-init=pattern",
            "-ftrivial-auto-var-init=uninitialized",
            "-fallow-store-data-races",
            "-ffast-math",
            // Code generation.
            "-falign-functions=32",
            "-falign-labels=1",
            "-fpatchable-function-entry=16,0",
            "-fcf-protection=full",
            "-fstack-protector-all",
            "-fPIE",
            "-fno-omit-frame-pointer",
            // Target.
            "-mcmodel=large",
            "-mindirect-branch=thunk",
            "-mfunction-return=keep",
            "-mpreferred-stack-boundary=4",
            "-mtune=native",
            "-march=native",
            "-mno-sse3",
            "-msse",
            "-m80387",
            "-m32",
            "-mabi=ms",
            // Optimization levels.
            "-O0",
            "-O3",
            "-Os",
            "-O",
            // Fixed by the target, with another value.
            "-std=gnu17",
            "-std=c11",
        ] {
            let error = validate_args(
                &args(&["-mno-80387", near_miss]),
                CTarget::X86_64LinuxKernel,
                COptimization::O2,
                kbuild(),
            )
            .expect_err(near_miss);
            assert!(
                error.contains(&format!("argument 2 `{near_miss}`")),
                "{near_miss}: {error}"
            );
        }
    }

    #[test]
    fn a_unit_names_only_the_projects_optimization_level() {
        // The project's level is a fixed argument; a unit may repeat it, as
        // the recorded Kbuild command line does, without the safety options
        // GCC no longer needs once Click checks what they guarded.
        for profile in [None, kbuild()] {
            validate_args(
                &args(&["-O2"]),
                CTarget::X86_64LinuxKernel,
                COptimization::O2,
                profile,
            )
            .unwrap();
        }
        for (level, other) in [(COptimization::O2, "-O0"), (COptimization::O0, "-O2")] {
            let error = validate_args(&args(&[other]), CTarget::X86_64LinuxKernel, level, kbuild())
                .unwrap_err();
            assert!(
                error.contains(&format!(
                    "argument 1 `{other}` names an optimization level; the project verifies its units at `{}`",
                    level.flag()
                )),
                "{error}"
            );
        }
        let error = validate_args(
            &args(&["-D__OPTIMIZE__"]),
            CTarget::X86_64LinuxUserspace,
            COptimization::O0,
            None,
        )
        .unwrap_err();
        assert!(
            error.contains("cannot override optimization macro __OPTIMIZE__"),
            "{error}"
        );
    }

    #[test]
    fn an_optimizing_build_keeps_strict_aliasing_off_until_the_check_is_complete() {
        let optimized = fixed_args(CTarget::X86_64LinuxUserspace, COptimization::O2);
        assert!(optimized.iter().any(|arg| arg == "-O2"));
        assert!(optimized.iter().any(|arg| arg == "-fno-strict-aliasing"));
        let unoptimized = fixed_args(CTarget::X86_64LinuxUserspace, COptimization::O0);
        assert!(unoptimized.iter().any(|arg| arg == "-O0"));
        assert!(!unoptimized.iter().any(|arg| arg == "-fno-strict-aliasing"));
    }

    #[test]
    fn kbuild_profile_disables_sse_only_beside_the_x87() {
        for option in ["-mno-sse", "-mno-sse2"] {
            let error = validate_args(
                &args(&["-Wall", option]),
                CTarget::X86_64LinuxKernel,
                COptimization::O2,
                kbuild(),
            )
            .unwrap_err();
            assert!(
                error.contains(&format!("argument 2 `{option}` needs `-mno-80387`"))
                    && error.contains("excess precision"),
                "{error}"
            );
            validate_args(
                &args(&["-mno-80387", option]),
                CTarget::X86_64LinuxKernel,
                COptimization::O2,
                kbuild(),
            )
            .unwrap();
        }
    }

    #[test]
    fn option_profiles_are_named_and_target_bound() {
        assert!(
            OptionProfile::named("linux-6.8-x86_64-kbuild", CTarget::X86_64LinuxKernel).is_ok()
        );
        let unknown = OptionProfile::named("linux-6.9-x86_64-kbuild", CTarget::X86_64LinuxKernel)
            .unwrap_err();
        assert!(
            unknown.contains("unknown compiler option profile"),
            "{unknown}"
        );
        let wrong_target =
            OptionProfile::named("linux-6.8-x86_64-kbuild", CTarget::X86_64LinuxUserspace)
                .unwrap_err();
        assert!(
            wrong_target.contains("applies only to target"),
            "{wrong_target}"
        );
    }

    /// Every recorded rbtree option is classified and accepted under the
    /// profile.
    #[test]
    fn linux_rbtree_vector_is_classified_by_the_kbuild_profile() {
        let project: serde_json::Value = serde_json::from_slice(
            &fs::read(crate::workspace_root().join("integrations/linux-rbtree/click.project.json"))
                .unwrap(),
        )
        .unwrap();
        let config = &project["units"]["linux"];
        assert_eq!(config["option_profile"], "linux-6.8-x86_64-kbuild");
        let vector = config["args"]
            .as_array()
            .unwrap()
            .iter()
            .map(|argument| argument.as_str().unwrap().to_string())
            .collect::<Vec<_>>();
        validate_args(
            &vector,
            CTarget::X86_64LinuxKernel,
            COptimization::O2,
            kbuild(),
        )
        .unwrap();
    }

    /// The classification table in the `click import` reference lists exactly
    /// the profile's accepted spellings, and for each the options it needs.
    #[test]
    fn kbuild_profile_matches_its_documented_classification() {
        let docs =
            fs::read_to_string(crate::workspace_root().join("docs/reference/cli/capture.md"))
                .unwrap();
        let heading = "### Option profile `linux-6.8-x86_64-kbuild`";
        let section = docs
            .split_once(heading)
            .unwrap_or_else(|| panic!("missing `{heading}`"))
            .1;
        let section = section.split("\n#").next().unwrap();
        let profile = kbuild().unwrap();
        let mut accepted = BTreeSet::new();
        for row in section.lines().filter(|line| line.starts_with("| `")) {
            let cells = row.split(" | ").collect::<Vec<_>>();
            let spelling = cells[0]
                .trim_start_matches("| `")
                .split('`')
                .next()
                .unwrap()
                .to_string();
            match cells[1] {
                "Accepted" => assert!(profile.requirements(&spelling).is_empty(), "{row}"),
                verdict if verdict.starts_with("Accepted with ") => {
                    let documented = verdict["Accepted with ".len()..]
                        .split(", ")
                        .map(|required| required.trim_matches('`'))
                        .collect::<Vec<_>>();
                    assert_eq!(documented, profile.requirements(&spelling), "{row}");
                }
                "Base" | "Fixed" => continue,
                verdict => panic!("unknown verdict `{verdict}` in {row}"),
            }
            assert!(accepted.insert(spelling), "{row}");
        }
        assert_eq!(
            accepted,
            profile.accepted().iter().map(|s| s.to_string()).collect()
        );
    }

    #[test]
    fn dependency_lexer_preserves_escaped_spaces() {
        assert_eq!(
            dep_tokens("x.o: a\\ b.h c\\#d.h\\\n next.h\n").unwrap(),
            vec!["x.o", "a b.h", "c#d.h", "next.h"]
        );
    }

    #[test]
    fn relative_paths_are_anchored_to_the_process_directory() {
        let resolved = absolute_path(Path::new("Cargo.toml"), Path::new(".")).unwrap();
        assert!(resolved.is_absolute());
        assert!(resolved.ends_with("Cargo.toml"));
    }

    #[cfg(unix)]
    #[test]
    fn dependency_symlink_escape_is_rejected() {
        let root =
            std::env::temp_dir().join(format!("click-import-symlink-{}", std::process::id()));
        let outside =
            std::env::temp_dir().join(format!("click-import-outside-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_file(&outside);
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("x.c"), b"source").unwrap();
        fs::write(&outside, b"outside").unwrap();
        std::os::unix::fs::symlink(&outside, root.join("escape.h")).unwrap();
        let dep = format!("x.o: {}\n", root.join("escape.h").display());
        let roots = vec![fs::canonicalize(&root).unwrap()];
        assert!(
            parse_dependencies(
                dep.as_bytes(),
                &root.join("x.c"),
                ".",
                &roots,
                &BTreeSet::new(),
                &materialize_click_headers(CTarget::X86_64LinuxKernel).unwrap()
            )
            .is_err()
        );
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_file(&outside);
    }

    #[cfg(unix)]
    #[test]
    fn headers_opened_through_a_symlink_are_recorded_by_the_opened_path() {
        let root = std::env::temp_dir().join(format!("click-import-linked-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("sub/deep")).unwrap();
        let root = fs::canonicalize(&root).unwrap();
        for file in ["x.c", "plain.h", "sub/x.h"] {
            fs::write(root.join(file), file).unwrap();
        }
        std::os::unix::fs::symlink("sub/x.h", root.join("y.h")).unwrap();
        std::os::unix::fs::symlink("sub/deep", root.join("link")).unwrap();
        let [inputs, _, linked] = parse_dependencies(
            format!(
                "x.o: x.c plain.h sub/deep/../x.h y.h link/../x.h {0}/y.h {0}/sub/x.h\n",
                root.display()
            )
            .as_bytes(),
            &root.join("x.c"),
            root.to_str().unwrap(),
            std::slice::from_ref(&root),
            &BTreeSet::new(),
            &materialize_click_headers(CTarget::X86_64LinuxUserspace).unwrap(),
        )
        .unwrap();
        assert_eq!(inputs.len(), 2);
        let digest = hex_digest(b"sub/x.h");
        let path = |name| root.join(name).to_string_lossy().into_owned();
        assert_eq!(
            linked,
            BTreeMap::from([(path("link/../x.h"), digest.clone()), (path("y.h"), digest)])
        );
        fs::remove_dir_all(&root).unwrap();
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: runs GCC"]
    fn moving_a_header_symlink_refuses_the_locked_unit() {
        let base = std::env::temp_dir().join(format!("click-import-moved-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        for directory in ["project/include", "project/build", "upstream"] {
            fs::create_dir_all(base.join(directory)).unwrap();
        }
        let base = fs::canonicalize(&base).unwrap();
        let project_root = base.join("project");
        let include = project_root.join("include");
        fs::write(include.join("seven.h"), "#define VALUE 7\n").unwrap();
        fs::write(include.join("five.h"), "#define VALUE 5\n").unwrap();
        let point = |target| {
            let _ = fs::remove_file(include.join("y.h"));
            std::os::unix::fs::symlink(target, include.join("y.h")).unwrap();
        };
        let absolute = include.to_string_lossy().into_owned();
        // The working directory is the unit's root, which need not hold the
        // header, or even lie in the project.
        for (root, include) in [
            (".", "include"),
            ("build", "../include"),
            ("build", &absolute),
            ("../upstream", &absolute),
        ] {
            point("seven.h");
            let unit = project_root.join(root);
            fs::write(unit.join("x.c"), "#include \"y.h\"\nint v = VALUE;\n").unwrap();
            let project_file = project_root.join(crate::project::FILE_NAME);
            fs::write(
                &project_file,
                serde_json::json!({"units": {"x": {
                    "language": "c",
                    "root": root,
                    "compiler": "/usr/bin/gcc",
                    "env": {"PATH": "/usr/bin:/bin"},
                    "args": [format!("-I{include}")],
                    "sources": {"x.c": {}}
                }}})
                .to_string(),
            )
            .unwrap();
            let project = crate::project::Project::load(&project_file).unwrap();
            project.lock().unwrap();
            let load = || {
                let source = fs::canonicalize(unit.join("x.c")).ok();
                project.prepared_sources(&[("x.c".into(), source)])
            };
            assert!(load().is_ok(), "{root} {include}");
            point("five.h");
            let error = load().expect_err("the link moved");
            assert!(
                error.contains("through a symbolic link"),
                "{root} {include}: {error}"
            );
        }
        let _ = fs::remove_dir_all(&base);
    }

    // macOS `/usr/bin/gcc` is Apple Clang and has no GNU `cc1` executable.
    #[cfg(not(target_os = "macos"))]
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 3s in the parallel gate"]
    fn real_gcc_round_trip_uses_fixed_c_profile() {
        let root = std::env::temp_dir().join(format!("click-import-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("x.c"),
            b"#define VALUE 7\nint imported = VALUE;\nconst char *source_file = __FILE__;\n",
        )
        .unwrap();
        let project_file = root.join(crate::project::FILE_NAME);
        fs::write(
            &project_file,
            serde_json::json!({"target": "x86_64-unknown-linux-gnu", "mode": "kernel", "units": {"x": {
                "language": "c",
                "compiler": "/usr/bin/gcc",
                "env": {"PATH": "/usr/bin:/bin"},
                "sources": {"x.c": {}}
            }}})
            .to_string(),
        )
        .unwrap();
        let project = crate::project::Project::load(&project_file).unwrap();
        project.lock().unwrap();
        let Some(crate::project::UnitSelection::C(imports)) = project
            .prepared_sources(&[("x.c".into(), fs::canonicalize(root.join("x.c")).ok())])
            .unwrap()
        else {
            panic!("the unit prepares its C source");
        };
        assert!(imports[0].source().contains("imported = 7"));
        assert!(imports[0].source().contains("source_file = \"x.c\""));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn malformed_inputs_and_diagnostics_remain_bounded() {
        assert!(bounded_error("é".repeat(20000)).len() <= 16 * 1024);
        assert_eq!(
            dep_tokens("x.o: dollar$$.h\n").unwrap(),
            vec!["x.o", "dollar$.h"]
        );
    }

    #[cfg(unix)]
    #[test]
    fn nonregular_inputs_and_cancelled_states_fail_promptly() {
        use std::os::unix::ffi::OsStrExt;
        let path = std::env::temp_dir().join(format!("click-import-fifo-{}", std::process::id()));
        let _cleanup = RemoveFile(path.clone());
        let name = std::ffi::CString::new(path.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(name.as_ptr(), 0o600) }, 0);
        assert!(
            read_regular(&path, 64, "config", Leaf::Follow)
                .unwrap_err()
                .contains("regular")
        );
        assert!(file_digest(&path).unwrap_err().contains("regular"));
        let cancelled = crate::instrumentation::with_deadline(Duration::ZERO, || {
            inventory_roots(&[path], &BTreeSet::new())
        });
        assert!(cancelled.unwrap_err().contains("deadline"));
    }

    #[test]
    fn root_inventory_scales_once_per_selected_file() {
        let root =
            std::env::temp_dir().join(format!("click-import-root-scaling-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        for size in [16usize, 32, 64, 128] {
            let input = root.join(format!("n{size}"));
            fs::create_dir(&input).unwrap();
            let mut roots = vec![input.clone()];
            for index in 0..size {
                let dir = input.join(format!("d{index:04}"));
                fs::create_dir(&dir).unwrap();
                let file = dir.join("input.h");
                fs::write(&file, "#define VALUE 1\n").unwrap();
                roots.push(dir);
                roots.push(file);
            }
            roots.sort();
            let compact = inventory_roots(std::slice::from_ref(&input), &BTreeSet::new()).unwrap();
            let overlapping = inventory_roots(&roots, &BTreeSet::new()).unwrap();
            assert_eq!(compact.entries.len(), 2 * size + 1);
            assert_eq!(
                overlapping, compact,
                "overlapping roots must not rehash selected files"
            );
            assert_eq!(prune_roots(roots.clone()), vec![input.clone()]);
            assert!(root_contains(&roots, &input.join("d0000/input.h")));
            assert!(!root_contains(&roots, &root.join("outside.h")));
        }
        fs::remove_dir_all(root).unwrap();
    }
}
