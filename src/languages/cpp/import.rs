//! Locked semantic imports produced by the pinned C++ frontend.
//!
//! `prepare_unit` is the only operation in this module that executes the
//! Clang-based exporter. `load_unit` validates a project unit's sources, lock,
//! and stored semantic artifacts without consulting or executing the exporter.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use serde::{Deserialize, Serialize};

use super::schema::{
    CppExceptionBehavior, CppExport, CppLibraryAssertion, CppPreprocessorFile, CppProfile,
    CppStatement, MAX_PREPROCESSOR_FILES, STANDARD, TARGET,
};
use crate::languages::c::target::COptimization;
use crate::languages::compiler_process::{CompilerLimits, run_compiler};
use crate::languages::envelope::{self, Entry, SourceParts};
use crate::languages::inputs::{Leaf, hex_digest};
use crate::languages::portable_paths::PathLabels;
use crate::source::write_file_atomically;

const CONFIG_SCHEMA: u32 = 6;
const MAX_COMPILATION_DATABASE_BYTES: usize = 16 << 20;
const MAX_SOURCE_BYTES: usize = 1 << 20;
const MAX_DEPENDENCIES: usize = 64;
const MAX_PREPROCESSOR_FILE_BYTES: usize = 4 << 20;
const MAX_PREPROCESSOR_TOTAL_BYTES: usize = 128 << 20;
const MAX_EXPORTER_BYTES: usize = 64 << 20;
const MAX_ARTIFACT_BYTES: usize = 8 << 20;
const MAX_DIAGNOSTIC_BYTES: usize = 64 << 10;

#[derive(Clone, Debug)]
pub struct PreparedCppImport {
    inner: Arc<PreparedInner>,
}

#[derive(Debug)]
struct PreparedInner {
    logical_source: String,
    identity: String,
    export: CppExport,
    interfaces: std::collections::BTreeSet<String>,
    execution: crate::languages::ExecutionCache,
}

impl PreparedCppImport {
    pub fn logical_source(&self) -> &str {
        &self.inner.logical_source
    }

    pub fn identity(&self) -> &str {
        &self.inner.identity
    }

    pub(super) fn assumes(&self, path: &[String]) -> bool {
        self.inner.interfaces.contains(&path.join("::"))
    }

    pub fn export(&self) -> &CppExport {
        &self.inner.export
    }

    pub(crate) fn prepared_execution(
        &self,
    ) -> Result<Arc<crate::languages::PreparedExecution>, String> {
        self.inner
            .execution
            .get_or_lower(|| super::lowering::prepare_execution(self))
    }
}

#[derive(Clone, Copy)]
struct Config<'a> {
    unit: &'a UnitConfig,
    source: &'a UnitSource,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Lock {
    schema: u32,
    compilation_database_sha256: String,
    source_sha256: String,
    logical_source_sha256: String,
    dependencies: BTreeMap<String, String>,
    preprocessor_files: BTreeMap<String, LockedPreprocessorFile>,
    profile: CppProfile,
    /// A project unit's roots at preparation, absolute: the unit root, then
    /// the project root. Preprocessor inputs under them are rechecked
    /// relative to the roots' current locations; inputs outside them are
    /// pinned by their recorded digest.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    prepared_roots: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct LockedPreprocessorFile {
    canonical_path: String,
    sha256: String,
}

/// A C++ unit's section of its project lock entry: for each logical source,
/// what the envelope's common fields do not record
/// (`crate::languages::envelope`).
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Section {
    sources: BTreeMap<String, SectionSource>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SectionSource {
    schema: u32,
    source_sha256: String,
    logical_source_sha256: String,
    compilation_database_sha256: String,
    dependencies: BTreeMap<String, String>,
    /// The canonical path of each preprocessor input whose accessed path
    /// differs from it.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    canonical_paths: BTreeMap<String, String>,
    profile: CppProfile,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    prepared_roots: Vec<String>,
}

const LANGUAGE_NAME: &str = "c++";

/// Each logical source contributes its lock and project-relative artifact.
/// The capture digest and pinned frontend are shared by the entire unit.
fn lock_entry(
    unit: &UnitConfig,
    locks: BTreeMap<String, (Lock, envelope::Artifact)>,
) -> Result<Entry, String> {
    if locks.is_empty() {
        return Err("a C++ unit lists a source".into());
    }
    let mut sources = BTreeMap::new();
    let mut section = Section {
        sources: BTreeMap::new(),
    };
    for (logical, (lock, artifact)) in locks {
        let inputs = lock
            .preprocessor_files
            .iter()
            .map(|(accessed, file)| (accessed.clone(), file.sha256.clone()))
            .collect();
        sources.insert(logical.clone(), SourceParts { inputs, artifact });
        section.sources.insert(
            logical,
            SectionSource {
                schema: lock.schema,
                source_sha256: lock.source_sha256,
                logical_source_sha256: lock.logical_source_sha256,
                compilation_database_sha256: lock.compilation_database_sha256,
                dependencies: lock.dependencies,
                canonical_paths: lock
                    .preprocessor_files
                    .iter()
                    .filter(|(accessed, file)| **accessed != file.canonical_path)
                    .map(|(accessed, file)| (accessed.clone(), file.canonical_path.clone()))
                    .collect(),
                profile: lock.profile,
                prepared_roots: lock.prepared_roots,
            },
        );
    }
    Ok(Entry::new(
        LANGUAGE_NAME,
        unit.capture_digest(),
        envelope::Frontend {
            name: "clang".into(),
            identity: super::schema::frontend_profile_identity(),
        },
        sources,
        serde_json::to_value(section).expect("a C++ lock section serializes"),
    ))
}

/// The lock and artifact recorded for `logical`.
fn entry_lock<'a>(
    entry: &'a Entry,
    section: &Section,
    logical: &str,
) -> Result<(Lock, &'a envelope::Artifact), String> {
    let part = section.sources.get(logical).ok_or_else(|| {
        format!("the project lock has no source `{logical}`; run `click capture`")
    })?;
    let recorded = entry.sources.get(logical).ok_or_else(|| {
        format!("the project lock has no source `{logical}`; run `click capture`")
    })?;
    let lock = Lock {
        schema: part.schema,
        compilation_database_sha256: part.compilation_database_sha256.clone(),
        source_sha256: part.source_sha256.clone(),
        logical_source_sha256: part.logical_source_sha256.clone(),
        dependencies: part.dependencies.clone(),
        preprocessor_files: recorded
            .inputs
            .iter()
            .map(|(accessed, sha256)| {
                (
                    accessed.clone(),
                    LockedPreprocessorFile {
                        canonical_path: part
                            .canonical_paths
                            .get(accessed)
                            .unwrap_or(accessed)
                            .clone(),
                        sha256: sha256.clone(),
                    },
                )
            })
            .collect(),
        profile: part.profile.clone(),
        prepared_roots: part.prepared_roots.clone(),
    };
    Ok((lock, &recorded.artifact))
}

/// The resolved inputs and outputs of one export.
struct ExportInputs<'a> {
    exporter: &'a Path,
    compilation_database: &'a Path,
    working_directory: &'a Path,
    /// The artifact and lock outputs, which no input may be.
    outputs: &'a [PathBuf; 2],
}

/// Runs the exporter twice on `config` and returns the lock and the
/// artifact, without writing either.
fn export(
    config: Config<'_>,
    inputs: &ExportInputs<'_>,
    compilation_database_sha256: String,
) -> Result<(Lock, Vec<u8>), String> {
    let ExportInputs {
        exporter,
        compilation_database,
        working_directory,
        ..
    } = *inputs;
    if !working_directory.is_dir() {
        return Err(format!(
            "C++ working directory `{}` is not a directory",
            working_directory.display()
        ));
    }
    let source = resolve_source(config, working_directory)?;
    let logical_source = resolve_logical_source(config, working_directory)?;
    let dependencies = resolve_dependencies(config, working_directory)?;
    reject_output_collisions(inputs, &source, &logical_source, &dependencies)?;

    let exporter_bytes = read_stable(exporter, MAX_EXPORTER_BYTES, "C++ exporter")?;
    let compilation_database_before = read_stable(
        compilation_database,
        MAX_COMPILATION_DATABASE_BYTES,
        "C++ compilation database",
    )?;
    let source_before = read_stable(&source, MAX_SOURCE_BYTES, "C++ source")?;
    let logical_source_before =
        read_stable(&logical_source, MAX_SOURCE_BYTES, "C++ logical source")?;
    let dependency_bytes_before = read_dependencies(&dependencies)?;
    let dependency_digests = dependency_digests(config, &dependency_bytes_before)?;
    let mut arguments = vec![
        "--logical-source".into(),
        config.source.logical_source.clone(),
        "--logical-source-path".into(),
        logical_source.to_string_lossy().into_owned(),
    ];
    for function in &config.source.functions {
        arguments.extend(["--function".into(), function.clone()]);
    }
    for name in &config.unit.interfaces {
        arguments.extend(["--interface".into(), name.clone()]);
    }
    for template in &config.source.templates {
        arguments.extend(["--generic-template".into(), template.clone()]);
    }
    for record in super::standard_library::LAYOUT_FREE_RECORDS {
        arguments.extend(["--layout-free-library-record".into(), (*record).into()]);
    }
    arguments.extend([
        "--compiler-builtins".into(),
        crate::languages::c::syntax::compiler_builtins::signed_names(),
        "--source".into(),
        source.to_string_lossy().into_owned(),
        "--dependency-root".into(),
        working_directory.to_string_lossy().into_owned(),
        "--compilation-database".into(),
        compilation_database.to_string_lossy().into_owned(),
        "--exception-behavior".into(),
        config.source.exception_behavior.as_str().into(),
        "--library-assertions".into(),
        serde_json::to_string(&config.source.library_assertions)
            .map_err(|error| format!("encode C++ library contracts: {error}"))?,
    ]);
    let check_inputs = || -> Result<(), String> {
        if read_stable(&source, MAX_SOURCE_BYTES, "C++ source")? != source_before {
            return Err("C++ source changed during semantic export".into());
        }
        if read_stable(&logical_source, MAX_SOURCE_BYTES, "C++ logical source")?
            != logical_source_before
        {
            return Err("C++ logical source changed during semantic export".into());
        }
        if read_dependencies(&dependencies)? != dependency_bytes_before {
            return Err("C++ dependency changed during semantic export".into());
        }
        if read_stable(exporter, MAX_EXPORTER_BYTES, "C++ exporter")? != exporter_bytes {
            return Err("C++ exporter changed during semantic export".into());
        }
        if read_stable(
            compilation_database,
            MAX_COMPILATION_DATABASE_BYTES,
            "C++ compilation database",
        )? != compilation_database_before
        {
            return Err("C++ compilation database changed during semantic export".into());
        }
        Ok(())
    };
    check_cpp_exporter_identity(exporter, working_directory)?;
    let artifact = run_cpp_exporter(
        exporter,
        &arguments,
        working_directory,
        &config.source.logical_source,
    )?;
    check_inputs()?;
    let export = decode_artifact(&artifact, config, &dependencies)?;
    let preprocessor_files_before = read_preprocessor_files(&export.preprocessor_files)?;
    validate_library_headers(config, &dependencies, &preprocessor_files_before)?;
    let repeated = run_cpp_exporter(
        exporter,
        &arguments,
        working_directory,
        &config.source.logical_source,
    )?;
    check_inputs()?;
    if repeated != artifact {
        return Err("C++ semantic export changed while locking preprocessor inputs".into());
    }
    let preprocessor_files_after = read_preprocessor_files(&export.preprocessor_files)?;
    if preprocessor_files_before != preprocessor_files_after {
        return Err("C++ preprocessor input changed during semantic export".into());
    }
    // The compiler may open a file no configured input names, such as a
    // header the source includes; none may be an output.
    crate::languages::inputs::reject_output_collisions(
        &[
            ("C++ artifact", &inputs.outputs[0]),
            ("C++ lock", &inputs.outputs[1]),
        ],
        preprocessor_files_after
            .values()
            .map(|file| ("preprocessor", Path::new(&file.canonical_path))),
    )?;
    let source_sha256 = hex_digest(&source_before);
    let logical_source_sha256 = hex_digest(&logical_source_before);
    let lock = Lock {
        schema: CONFIG_SCHEMA,
        compilation_database_sha256,
        source_sha256,
        logical_source_sha256,
        dependencies: dependency_digests,
        preprocessor_files: preprocessor_files_after,
        profile: export.profile,
        prepared_roots: Vec::new(),
    };
    Ok((lock, artifact))
}

/// Ask the exporter at `exporter` for its identity and refuse one that is not
/// the pinned front end, before it exports anything.
fn check_cpp_exporter_identity(exporter: &Path, working_directory: &Path) -> Result<(), String> {
    let output = run_compiler(
        exporter,
        &["--identity".to_string()],
        working_directory,
        &BTreeMap::new(),
        CompilerLimits {
            timeout: Duration::from_secs(10),
            max_stdout_bytes: 4096,
            max_stderr_bytes: MAX_DIAGNOSTIC_BYTES,
        },
    )
    .map_err(|error| {
        format!(
            "C++ exporter `{}` did not report its identity ({error}); rebuild it with scripts/build-cpp-exporter.sh",
            exporter.display()
        )
    })?;
    super::schema::check_exporter_identity(&String::from_utf8_lossy(&output.stdout)).map_err(
        |error| {
            format!(
                "{error}; rebuild `{}` with scripts/build-cpp-exporter.sh",
                exporter.display()
            )
        },
    )
}

fn run_cpp_exporter(
    exporter: &Path,
    arguments: &[String],
    working_directory: &Path,
    logical_source: &str,
) -> Result<Vec<u8>, String> {
    let output = run_compiler(
        exporter,
        arguments,
        working_directory,
        &BTreeMap::new(),
        CompilerLimits {
            timeout: Duration::from_secs(10),
            max_stdout_bytes: MAX_ARTIFACT_BYTES,
            max_stderr_bytes: MAX_DIAGNOSTIC_BYTES,
        },
    )
    .map_err(|error| format!("export C++ source `{logical_source}`: {error}"))?;
    if !output.stderr.is_empty() {
        return Err(format!(
            "C++ exporter emitted diagnostics: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output.stdout)
}

/// Checks a lock against `config`'s current inputs and loads `artifact`.
/// `current_roots` are the current locations of a project unit's
/// `prepared_roots`.
fn load_locked(
    config: Config<'_>,
    lock: Lock,
    working_directory: &Path,
    artifact: Vec<u8>,
    current_roots: &[PathBuf; 2],
) -> Result<CppExport, String> {
    if lock.schema != CONFIG_SCHEMA {
        return Err(format!(
            "unsupported C++ import lock schema {}; expected {CONFIG_SCHEMA}",
            lock.schema
        ));
    }
    if lock.prepared_roots.len() != current_roots.len() {
        return Err("C++ import lock roots do not match its configuration".into());
    }
    let source = resolve_source(config, working_directory)?;
    let source_bytes = read_stable(&source, MAX_SOURCE_BYTES, "C++ source")?;
    if lock.source_sha256 != hex_digest(&source_bytes) {
        return Err(format!(
            "C++ source differs from the import lock: `{}`; refresh it",
            source.display()
        ));
    }
    let logical_source = resolve_logical_source(config, working_directory)?;
    let logical_source_bytes =
        read_stable(&logical_source, MAX_SOURCE_BYTES, "C++ logical source")?;
    if lock.logical_source_sha256 != hex_digest(&logical_source_bytes) {
        return Err(format!(
            "C++ logical source differs from the import lock: `{}`; refresh it",
            logical_source.display()
        ));
    }
    let dependencies = resolve_dependencies(config, working_directory)?;
    let dependency_bytes = read_dependencies(&dependencies)?;
    let dependency_digests = dependency_digests(config, &dependency_bytes)?;
    if lock.dependencies != dependency_digests {
        return Err("C++ dependency inventory differs from the import lock; refresh it".into());
    }
    let export = decode_artifact(&artifact, config, &dependencies)?;
    if lock.profile != export.profile {
        return Err("C++ semantic artifact profile differs from the import lock".into());
    }
    let roots = lock
        .prepared_roots
        .iter()
        .map(PathBuf::from)
        .zip(current_roots.iter().cloned())
        .collect::<Vec<_>>();
    let preprocessor_files = check_rooted_preprocessor_files(
        &export.preprocessor_files,
        &lock.preprocessor_files,
        &roots,
    )?;
    validate_library_headers(config, &dependencies, &preprocessor_files)?;

    Ok(export)
}

/// Checks a project unit's preprocessor inputs: each one under a prepared
/// root is re-read at the root's current location and must match the lock;
/// each one outside every root is pinned by its recorded digest. Returns the
/// inventory with rooted paths at their current locations.
fn check_rooted_preprocessor_files(
    files: &[CppPreprocessorFile],
    locked: &BTreeMap<String, LockedPreprocessorFile>,
    roots: &[(PathBuf, PathBuf)],
) -> Result<BTreeMap<String, LockedPreprocessorFile>, String> {
    super::budget::limit("preprocessor files", files.len(), MAX_PREPROCESSOR_FILES)?;
    if files.len() != locked.len() {
        return Err(
            "C++ preprocessor input inventory differs from the import lock; refresh it".into(),
        );
    }
    let mut total_bytes = 0usize;
    let mut current = BTreeMap::new();
    for file in files {
        let entry = locked
            .get(&file.accessed_path)
            .filter(|entry| entry.canonical_path == file.canonical_path)
            .ok_or("C++ preprocessor input inventory differs from the import lock; refresh it")?;
        let relocate = |recorded: &str| {
            roots.iter().find_map(|(prepared, now)| {
                Path::new(recorded)
                    .strip_prefix(prepared)
                    .ok()
                    .map(|relative| now.join(relative))
            })
        };
        let Some(path) = relocate(&file.canonical_path) else {
            current.insert(file.accessed_path.clone(), entry.clone());
            continue;
        };
        // The compiler opens the accessed path, so a retargeted symlink must
        // still resolve to the locked file.
        if let Some(accessed) = relocate(&file.accessed_path) {
            let resolved = fs::canonicalize(&accessed)
                .map_err(|error| format!("resolve C++ input `{}`: {error}", accessed.display()))?;
            if resolved != fs::canonicalize(&path).unwrap_or_else(|_| path.clone()) {
                return Err(format!(
                    "C++ input `{}` changed its resolved target since the import lock; run `click capture`",
                    accessed.display()
                ));
            }
        }
        let bytes = read_stable(&path, MAX_PREPROCESSOR_FILE_BYTES, "C++ preprocessor input")?;
        total_bytes = total_bytes
            .checked_add(bytes.len())
            .ok_or("C++ artifact budget exhausted: preprocessor bytes (counter overflow)")?;
        super::budget::limit(
            "preprocessor bytes",
            total_bytes,
            MAX_PREPROCESSOR_TOTAL_BYTES,
        )?;
        if hex_digest(&bytes) != entry.sha256 {
            return Err(format!(
                "C++ input `{}` differs from its import lock; run `click capture`",
                path.display()
            ));
        }
        current.insert(
            file.accessed_path.clone(),
            LockedPreprocessorFile {
                canonical_path: path.to_string_lossy().into_owned(),
                sha256: entry.sha256.clone(),
            },
        );
    }
    Ok(current)
}

fn decode_artifact(
    bytes: &[u8],
    config: Config<'_>,
    dependencies: &[(String, PathBuf)],
) -> Result<CppExport, String> {
    super::budget::check_serialized(bytes)?;
    let mut export: CppExport = serde_json::from_slice(bytes)
        .map_err(|error| format!("parse C++ semantic artifact: {error}"))?;
    // Older captures may give an unnamed axiom parameter an artificial
    // spelling. The exporter's declaration identity already marks its slot.
    for function in &mut export.reachable_functions {
        if function.axiom.is_none() {
            continue;
        }
        for parameter in &mut function.parameters {
            let slot = parameter
                .declaration_id
                .strip_prefix(&function.declaration_id)
                .and_then(|suffix| suffix.strip_prefix("@argument"));
            if slot.is_some_and(|slot| slot.parse::<u32>().is_ok()) {
                parameter.name.clear();
            }
        }
    }
    for function in &export.functions {
        if function.external && !config.unit.interfaces.contains(&function.path.join("::")) {
            return Err("the selected C++ function must be defined in its source".into());
        }
    }
    export.validate(
        &config.source.logical_source,
        &config.source.functions,
        config.unit.exceptions,
        config.source.exception_behavior,
        config.unit.rtti,
        &config.source.dependencies,
    )?;
    validate_standard_byte_declarations(&export, config, dependencies)?;
    // One explicit statement walk; contract lookup never scans the inventory per site.
    let contracts: BTreeMap<_, _> = config
        .source
        .library_assertions
        .iter()
        .map(|contract| (contract.function.as_str(), contract))
        .collect();
    let metadata_files: std::collections::BTreeSet<_> = export
        .preprocessor_files
        .iter()
        .map(|file| file.canonical_path.as_str())
        .collect();
    let dependency_files: BTreeMap<_, _> = dependencies
        .iter()
        .map(|(header, path)| (header.as_str(), path.to_string_lossy()))
        .collect();
    let mut pending = export
        .functions
        .iter()
        .map(|function| function.body.as_slice())
        .collect::<Vec<_>>();
    pending.extend(
        export
            .reachable_functions
            .iter()
            .map(|function| function.body.as_slice()),
    );
    for statement in super::schema::inventory_statements(pending) {
        match statement {
            CppStatement::ThrowIosFailure {
                constructor,
                declaration_file,
                ..
            } => {
                if contracts.get(constructor.function.as_str()).copied() != Some(constructor)
                    || dependency_files
                        .get(constructor.header.as_str())
                        .map(|path| path.as_ref())
                        != Some(declaration_file.as_str())
                    || !metadata_files.contains(declaration_file.as_str())
                {
                    return Err(
                        "opaque exception constructor differs from its pinned locked declaration"
                            .into(),
                    );
                }
            }
            CppStatement::LibraryAssert {
                contract, metadata, ..
            } => {
                if contracts.get(contract.function.as_str()).copied() != Some(contract) {
                    return Err("C++ artifact library assertion differs from its configured assumed contract".into());
                }
                for argument in metadata {
                    if let super::schema::CppLibraryMetadata::Literal(literal) = argument
                        && dependency_files
                            .get(literal.constructor.header.as_str())
                            .map(|path| path.as_ref())
                            != Some(literal.declaration_file.as_str())
                    {
                        return Err("C++ literal metadata declaration differs from its pinned constructor header".into());
                    }
                    if !metadata_files.contains(argument.declaration_file()) {
                        return Err("C++ library metadata declaration must belong to the locked preprocessor closure".into());
                    }
                }
            }
            _ => {}
        }
    }
    Ok(export)
}

/// Byte access is a language privilege of the actual pinned declaration, not
/// of an arbitrary enum with the same integer representation. This borrowed
/// metadata walk covers types in nested calls, conversions and expressions.
fn validate_standard_byte_declarations(
    export: &CppExport,
    config: Config<'_>,
    dependencies: &[(String, PathBuf)],
) -> Result<(), String> {
    use super::schema::CppType;
    use std::cell::RefCell;
    let paths: BTreeMap<_, _> = dependencies
        .iter()
        .map(|(name, path)| (name.as_str(), path))
        .collect();
    let preprocessor_paths: std::collections::BTreeSet<_> = export
        .preprocessor_files
        .iter()
        .map(|file| file.canonical_path.as_str())
        .collect();
    let checked = RefCell::new(std::collections::BTreeSet::new());
    let check_type = |ty: &CppType| -> Result<(), String> {
        fn check(
            ty: &CppType,
            paths: &BTreeMap<&str, &PathBuf>,
            checked: &RefCell<std::collections::BTreeSet<String>>,
            preprocessor_paths: &std::collections::BTreeSet<&str>,
        ) -> Result<(), String> {
            crate::instrumentation::record_deterministic_work(1);
            match ty {
                CppType::Pointer { pointee } | CppType::LvalueReference { pointee } => {
                    check(pointee, paths, checked, preprocessor_paths)
                }
                CppType::Enumeration { span, .. } if super::scalar::is_standard_byte(ty) => {
                    if (
                        span.start_line,
                        span.start_column,
                        span.end_line,
                        span.end_column,
                    ) != (69, 3, 69, 37)
                    {
                        return Err(
                            "std::byte requires the pinned standard declaration span".into()
                        );
                    }
                    if checked.borrow().contains(&span.file) {
                        return Ok(());
                    }
                    let path = paths
                        .get(span.file.as_str())
                        .ok_or("std::byte requires a locked standard header dependency")?;
                    if !path
                        .to_str()
                        .is_some_and(|path| preprocessor_paths.contains(path))
                    {
                        return Err("std::byte declaration header must belong to the locked preprocessor closure".into());
                    }
                    let bytes = read_stable(path, MAX_SOURCE_BYTES, "std::byte header")?;
                    if hex_digest(&bytes)
                        != "51409c852efecb6e4de3ef7c31e51e63ddd4ec376ee00e3c68e85e6579fa8648"
                    {
                        return Err(
                            "std::byte declaration header differs from the supported libstdc++ pin"
                                .into(),
                        );
                    }
                    checked.borrow_mut().insert(span.file.clone());
                    Ok(())
                }
                _ => Ok(()),
            }
        }
        check(ty, &paths, &checked, &preprocessor_paths)
    };
    let sources = std::collections::BTreeSet::from_iter(
        std::iter::once(config.source.logical_source.clone())
            .chain(config.source.dependencies.iter().cloned()),
    );
    for function in export.all_functions() {
        // An axiom has an interface and no source of its own: its types are
        // checked, and its synthetic spans name no file to check.
        if function.axiom.is_some() {
            for parameter in &function.parameters {
                check_type(&parameter.value_type)?;
            }
            check_type(&function.return_type)?;
            continue;
        }
        super::validity::check_function_with_types(
            function,
            &function.span.file,
            &sources,
            &check_type,
        )?;
    }
    for record in &export.records {
        for argument in &record.byte_template_arguments {
            check_type(&argument.value_type)?;
        }
        for field in &record.fields {
            check_type(&field.value_type)?;
        }
    }
    for constant in &export.constants {
        check_type(&constant.value_type)?;
    }
    Ok(())
}

fn dependency_digests(
    config: Config<'_>,
    dependencies: &BTreeMap<String, Vec<u8>>,
) -> Result<BTreeMap<String, String>, String> {
    let digests: BTreeMap<_, _> = dependencies
        .iter()
        .map(|(path, bytes)| (path.clone(), hex_digest(bytes)))
        .collect();
    for (function, header, sha256) in config
        .source
        .library_assertions
        .iter()
        .flat_map(CppLibraryAssertion::pins)
    {
        let digest = digests
            .get(header)
            .ok_or("C++ assumed library assertion header is missing from dependencies")?;
        if digest.as_str() != sha256 {
            return Err(format!(
                "C++ assumed library contract `{}` header hash differs from its explicit pin",
                function
            ));
        }
    }
    Ok(digests)
}

fn validate_library_headers(
    config: Config<'_>,
    dependencies: &[(String, PathBuf)],
    files: &BTreeMap<String, LockedPreprocessorFile>,
) -> Result<(), String> {
    if config.source.library_assertions.is_empty() {
        return Ok(());
    }
    let dependencies: BTreeMap<_, _> = dependencies
        .iter()
        .map(|(name, path)| (name.as_str(), path))
        .collect();
    let observed: BTreeMap<_, _> = files
        .values()
        .map(|file| (file.canonical_path.as_str(), file.sha256.as_str()))
        .collect();
    for (_, header, sha256) in config
        .source
        .library_assertions
        .iter()
        .flat_map(CppLibraryAssertion::pins)
    {
        let path = dependencies[header].to_string_lossy();
        if observed.get(path.as_ref()).copied() != Some(sha256) {
            return Err(
                "C++ assumed library contract header must be in the locked preprocessor closure"
                    .into(),
            );
        }
    }
    Ok(())
}

/// Replaces each label in `lock` and `artifact`, which `labels` names, by
/// its root, or each root by its label when `portable`. The artifact's
/// preprocessor inventory is sorted again under the new spelling, so a
/// portable artifact is the same from every checkout.
fn relabel(
    labels: &PathLabels,
    lock: &Lock,
    artifact: &[u8],
    portable: bool,
) -> Result<(Lock, Vec<u8>), String> {
    let replace = |text: &str| {
        if portable {
            labels.to_portable(text)
        } else {
            labels.to_absolute(text)
        }
    };
    let artifact = std::str::from_utf8(artifact)
        .map_err(|_| "C++ semantic artifact is not UTF-8".to_string())?;
    let mut value: serde_json::Value = serde_json::from_str(&replace(artifact))
        .map_err(|error| format!("parse C++ semantic artifact: {error}"))?;
    if let Some(files) = value
        .get_mut("preprocessor_files")
        .and_then(serde_json::Value::as_array_mut)
    {
        files.sort_by(|left, right| {
            left["accessed_path"]
                .as_str()
                .cmp(&right["accessed_path"].as_str())
        });
    }
    let mut artifact = serde_json::to_vec_pretty(&value).map_err(|error| error.to_string())?;
    artifact.push(b'\n');
    let text = serde_json::to_string(lock).map_err(|error| error.to_string())?;
    let lock: Lock = serde_json::from_str(&replace(&text))
        .map_err(|error| format!("parse C++ import lock: {error}"))?;
    Ok((lock, artifact))
}

/// Where a loaded lock places the pinned Clang's resource directory, whose
/// builtin headers lie outside every project root: they are pinned by their
/// recorded digest and never read, so the directory need not exist.
const PINNED_RESOURCE_ROOT: &str = "/click-pinned-clang-resource";

/// The pinned Clang resource directory the exporter at `exporter` supplies
/// to a command that names none.
fn exporter_resource_directory(
    exporter: &Path,
    working_directory: &Path,
) -> Result<PathBuf, String> {
    let output = run_compiler(
        exporter,
        &["--print-resource-dir".to_string()],
        working_directory,
        &BTreeMap::new(),
        CompilerLimits {
            timeout: Duration::from_secs(10),
            max_stdout_bytes: 4096,
            max_stderr_bytes: MAX_DIAGNOSTIC_BYTES,
        },
    )
    .map_err(|error| format!("ask the C++ exporter for its resource directory: {error}"))?;
    let text = String::from_utf8(output.stdout)
        .map_err(|_| "the C++ exporter's resource directory is not UTF-8".to_string())?;
    Ok(PathBuf::from(text.trim()))
}

fn validate_config(Config { unit, source }: Config<'_>) -> Result<(), String> {
    if !matches!(source.exception_behavior, CppExceptionBehavior::NormalOnly) && !unit.exceptions {
        return Err("exception import requires C++ exceptions enabled".into());
    }
    for (label, value) in [
        ("source", source.translation_unit.as_str()),
        ("logical source", source.logical_source.as_str()),
        (
            "function",
            source
                .functions
                .first()
                .map(String::as_str)
                .unwrap_or_default(),
        ),
        ("artifact", source.artifact.as_str()),
    ] {
        if value.is_empty() || value.as_bytes().contains(&0) {
            return Err(format!("C++ import config has invalid {label}"));
        }
    }
    validate_relative_path(&source.translation_unit, "source")?;
    validate_relative_path(&source.logical_source, "logical source")?;
    validate_relative_path(&source.artifact, "artifact")?;
    let mut previous_dependency: Option<&str> = None;
    for dependency in &source.dependencies {
        validate_relative_path(dependency, "dependency")?;
        if dependency.is_empty()
            || dependency.as_bytes().contains(&0)
            || previous_dependency.is_some_and(|previous| previous >= dependency.as_str())
        {
            return Err("C++ dependencies must be unique sorted relative paths".into());
        }
        previous_dependency = Some(dependency);
    }
    if source.library_assertions.len() > 64 {
        return Err("C++ assumed library assertion inventory exceeds its size limit".into());
    }
    let mut previous_contract: Option<&str> = None;
    for contract in &source.library_assertions {
        contract.validate()?;
        if previous_contract.is_some_and(|previous| previous >= contract.function.as_str()) {
            return Err(
                "C++ assumed library assertions must have unique sorted function names".into(),
            );
        }
        if contract.pins().any(|(_, header, _)| {
            source
                .dependencies
                .binary_search_by(|name| name.as_str().cmp(header))
                .is_err()
        }) {
            return Err(
                "C++ assumed library assertion header must be an explicit dependency".into(),
            );
        }
        previous_contract = Some(&contract.function);
    }
    if Path::new(&source.translation_unit)
        .extension()
        .and_then(|value| value.to_str())
        != Some("cpp")
    {
        return Err("the first C++ import slice requires a `.cpp` translation unit".into());
    }
    if !matches!(
        Path::new(&source.logical_source)
            .extension()
            .and_then(|value| value.to_str()),
        Some("cpp" | "h")
    ) {
        return Err("the first C++ import slice requires a `.cpp` or `.h` logical source".into());
    }
    if source.functions.is_empty() || source.functions.len() > 64 {
        return Err("a C++ import selects 1 to 64 functions".into());
    }
    for (index, function) in source.functions.iter().enumerate() {
        let mut components = function.rsplit("::");
        let member = components.next().unwrap_or_default();
        let valid_selector = (is_identifier(member)
            || matches!(
                member,
                "operator=" | "operator+=" | "operator-=" | "operator[]"
            ))
            && components.all(is_identifier);
        if !valid_selector {
            return Err("C++ function selector requires a function name or Class::method (including operator=, operator+=, operator-= and operator[])".into());
        }
        if source.functions[..index].contains(function) {
            return Err(format!("C++ function `{function}` is selected twice"));
        }
    }
    if source.translation_unit == source.artifact || source.logical_source == source.artifact {
        return Err("C++ source and semantic artifact paths must differ".into());
    }
    Ok(())
}

pub(super) fn is_identifier(value: &str) -> bool {
    let mut chars = value.chars();
    chars
        .next()
        .is_some_and(|first| first == '_' || first.is_ascii_alphabetic())
        && chars.all(|character| character == '_' || character.is_ascii_alphanumeric())
}

fn validate_relative_path(path: &str, label: &str) -> Result<(), String> {
    let path = Path::new(path);
    if path.is_absolute()
        || path.components().any(|component| {
            matches!(
                component,
                Component::ParentDir | Component::RootDir | Component::Prefix(_)
            )
        })
    {
        return Err(format!(
            "C++ {label} path must stay inside its configured root"
        ));
    }
    Ok(())
}

fn resolve_input(base: &Path, path: &str, label: &str) -> Result<PathBuf, String> {
    let joined = base.join(path);
    joined
        .canonicalize()
        .map_err(|error| format!("resolve {label} `{}`: {error}", joined.display()))
}

fn resolve_source(config: Config<'_>, working_directory: &Path) -> Result<PathBuf, String> {
    resolve_input(
        working_directory,
        &config.source.translation_unit,
        "C++ source",
    )
}

fn resolve_logical_source(config: Config<'_>, working_directory: &Path) -> Result<PathBuf, String> {
    resolve_input(
        working_directory,
        &config.source.logical_source,
        "C++ logical source",
    )
}

fn resolve_dependencies(
    config: Config<'_>,
    working_directory: &Path,
) -> Result<Vec<(String, PathBuf)>, String> {
    if config.source.dependencies.len() > MAX_DEPENDENCIES {
        return Err("C++ dependency inventory exceeds its bound".into());
    }
    config
        .source
        .dependencies
        .iter()
        .map(|dependency| {
            let path = resolve_input(working_directory, dependency, "C++ dependency")?;
            if !path.starts_with(working_directory) {
                return Err(format!(
                    "C++ dependency `{dependency}` escapes the configured working directory"
                ));
            }
            Ok((dependency.clone(), path))
        })
        .collect()
}

fn read_dependencies(
    dependencies: &[(String, PathBuf)],
) -> Result<BTreeMap<String, Vec<u8>>, String> {
    dependencies
        .iter()
        .map(|(name, path)| {
            read_stable(path, MAX_SOURCE_BYTES, "C++ dependency").map(|bytes| (name.clone(), bytes))
        })
        .collect()
}

fn read_preprocessor_files(
    files: &[CppPreprocessorFile],
) -> Result<BTreeMap<String, LockedPreprocessorFile>, String> {
    super::budget::limit("preprocessor files", files.len(), MAX_PREPROCESSOR_FILES)?;
    if files.is_empty() {
        return Err("C++ preprocessor file inventory must not be empty".into());
    }
    let mut total_bytes = 0usize;
    let mut result = BTreeMap::new();
    for file in files {
        let accessed = Path::new(&file.accessed_path);
        let canonical = accessed.canonicalize().map_err(|error| {
            format!(
                "resolve C++ preprocessor input `{}`: {error}",
                accessed.display()
            )
        })?;
        if canonical != Path::new(&file.canonical_path) {
            return Err(format!(
                "C++ preprocessor input `{}` changed its resolved target; refresh it",
                file.accessed_path
            ));
        }
        let bytes = read_stable(
            &canonical,
            MAX_PREPROCESSOR_FILE_BYTES,
            "C++ preprocessor input",
        )?;
        total_bytes = total_bytes
            .checked_add(bytes.len())
            .ok_or("C++ artifact budget exhausted: preprocessor bytes (counter overflow)")?;
        super::budget::limit(
            "preprocessor bytes",
            total_bytes,
            MAX_PREPROCESSOR_TOTAL_BYTES,
        )?;
        if accessed.canonicalize().ok().as_deref() != Some(canonical.as_path()) {
            return Err(format!(
                "C++ preprocessor input `{}` changed its resolved target while being read",
                file.accessed_path
            ));
        }
        result.insert(
            file.accessed_path.clone(),
            LockedPreprocessorFile {
                canonical_path: file.canonical_path.clone(),
                sha256: hex_digest(&bytes),
            },
        );
    }
    Ok(result)
}

fn artifact_path(config: Config<'_>) -> PathBuf {
    config.unit.project_root.join(&config.source.artifact)
}

fn reject_output_collisions(
    inputs: &ExportInputs<'_>,
    source: &Path,
    logical_source: &Path,
    dependencies: &[(String, PathBuf)],
) -> Result<(), String> {
    let [artifact, lock] = inputs.outputs;
    crate::languages::inputs::reject_output_collisions(
        &[("C++ artifact", artifact), ("C++ lock", lock)],
        [
            ("source", source),
            ("logical source", logical_source),
            ("exporter", inputs.exporter),
            ("compilation database", inputs.compilation_database),
        ]
        .into_iter()
        .chain(
            dependencies
                .iter()
                .map(|(_, path)| ("dependency", path.as_path())),
        ),
    )
}

/// Reads a C++ input or artifact, which must itself be a regular file.
fn read_stable(path: &Path, max: usize, label: &str) -> Result<Vec<u8>, String> {
    crate::languages::inputs::read_stable(path, max, label, Leaf::Refuse)
}

fn bounded_error(error: String) -> String {
    const MAX_CHARS: usize = 8_000;
    if error.chars().count() <= MAX_CHARS {
        error
    } else {
        format!(
            "{}... [diagnostic truncated]",
            error.chars().take(MAX_CHARS).collect::<String>()
        )
    }
}

/// A C++ unit of a Click project, as `click.project.json` describes it.
#[derive(Clone, Debug)]
pub(crate) struct UnitConfig {
    pub interfaces: std::collections::BTreeSet<String>,
    pub unit_name: String,
    /// The project root, absolute and canonical; artifact paths are
    /// relative to it.
    pub project_root: PathBuf,
    /// The digest of the unit's description, which each source's lock
    /// records.
    pub unit_digest: String,
    /// The unit's source root, absolute; the exporter's working directory.
    pub root: PathBuf,
    pub exceptions: bool,
    pub rtti: bool,
    /// The project's optimization level, which every source is exported at.
    pub optimization: COptimization,
    /// Click's own description of the build: arguments every source is
    /// compiled with, before its own.
    pub args: Vec<String>,
    pub lock_path: PathBuf,
}

/// One logical source of a C++ unit and the functions selected from it.
#[derive(Clone, Debug)]
pub(crate) struct UnitSource {
    pub logical_source: String,
    pub translation_unit: String,
    pub functions: Vec<String>,
    pub dependencies: Vec<String>,
    pub library_assertions: Vec<CppLibraryAssertion>,
    pub exception_behavior: CppExceptionBehavior,
    pub args: Vec<String>,
    /// The class templates verified once for every type argument.
    pub templates: Vec<String>,
    /// The artifact's path relative to the project root.
    pub artifact: String,
}

impl UnitConfig {
    // A signature-only export must never satisfy a request for the body.
    // Full captures remain usable by sidecars that need only a subset.
    fn capture_digest(&self) -> String {
        if self.interfaces.is_empty() {
            return self.unit_digest.clone();
        }
        hex_digest(&serde_json::to_vec(&(&self.unit_digest, &self.interfaces)).unwrap())
    }

    fn config<'a>(&'a self, source: &'a UnitSource) -> Result<Config<'a>, String> {
        crate::languages::compiler_process::check_operand(&source.translation_unit)?;
        validate_unit_args(&self.args, self.optimization)
            .map_err(|error| format!("unit `{}`: {error}", self.unit_name))?;
        validate_unit_args(&source.args, self.optimization).map_err(|error| {
            format!(
                "unit `{}` source `{}`: {error}",
                self.unit_name, source.logical_source
            )
        })?;
        let config = Config { unit: self, source };
        validate_config(config)?;
        Ok(config)
    }

    fn working_directory(&self) -> Result<PathBuf, String> {
        fs::canonicalize(&self.root).map_err(|error| {
            format!(
                "resolve the root `{}` of unit `{}`: {error}",
                self.root.display(),
                self.unit_name
            )
        })
    }

    /// The roots whose files are rechecked when loading: the unit root, then
    /// the project root.
    fn roots(&self) -> Result<[PathBuf; 2], String> {
        Ok([self.working_directory()?, self.project_root.clone()])
    }

    /// The compilation database Click synthesizes for one source from the
    /// unit's build description.
    fn compilation_database(
        &self,
        source: &UnitSource,
        working_directory: &Path,
    ) -> Result<Vec<u8>, String> {
        let mut arguments = vec![
            "clang++".to_string(),
            "-x".into(),
            "c++".into(),
            format!("-std={STANDARD}"),
            format!("--target={TARGET}"),
            if self.exceptions {
                "-fexceptions"
            } else {
                "-fno-exceptions"
            }
            .into(),
            if self.rtti { "-frtti" } else { "-fno-rtti" }.into(),
            self.optimization.flag().into(),
        ];
        if self.optimization.optimizes() {
            arguments.push("-fno-strict-aliasing".into());
        }
        arguments.extend(self.args.iter().chain(&source.args).cloned());
        arguments.extend([
            "-c".into(),
            source.translation_unit.clone(),
            "-o".into(),
            format!("{}.o", source.translation_unit),
        ]);
        serde_json::to_vec_pretty(&serde_json::json!([{
            "directory": working_directory,
            "file": source.translation_unit,
            "arguments": arguments,
        }]))
        .map_err(|error| format!("encode C++ compilation database: {error}"))
    }
}

/// The arguments Click sets itself for every C++ source; a unit may not name
/// them.
const FIXED_ARGUMENT_PREFIXES: &[&str] = &[
    "-std=",
    "--target=",
    "-target",
    "-x",
    "-fexceptions",
    "-fno-exceptions",
    "-frtti",
    "-fno-rtti",
    "-fstrict-aliasing",
    "-fno-strict-aliasing",
];

/// Spellings that are a preprocessor input, a semantic setting the exporter
/// observes from Clang, or affect only code generation and diagnostics
/// (`docs/reference/cli/capture.md#c-unit-arguments`).
const ACCEPTED_ARGUMENTS: &[&str] = &[
    "-nostdinc",
    "-nostdinc++",
    "-funsigned-char",
    "-fsigned-char",
    "-ffreestanding",
    "-g",
    "-fstack-protector",
    "-fstack-protector-strong",
    "-fstack-protector-all",
    "-fstack-clash-protection",
    "-fcf-protection",
    "-fcf-protection=full",
    "-w",
];

/// Preprocessor options that take a value, either joined or as the next
/// argument.
const VALUE_ARGUMENTS: &[&str] = &["-D", "-U", "-I", "-iquote", "-isystem", "-include"];

/// Checks a C++ unit's or source's arguments against the flag policy: each
/// is a preprocessor input, a semantic setting the exporter observes, or an
/// option affecting only code generation and diagnostics; Click itself sets
/// the language, target, optimization level and aliasing rules. As for C, an
/// argument may repeat the project's level but not name another.
fn validate_unit_args(args: &[String], optimization: COptimization) -> Result<(), String> {
    let mut index = 0;
    while index < args.len() {
        let argument = &args[index];
        let position = index + 1;
        index += 1;
        if argument.is_empty() || argument.contains('\0') {
            return Err(format!("argument {position} is empty or contains NUL"));
        }
        if argument == optimization.flag() {
            continue;
        }
        if argument.starts_with("-O") {
            return Err(format!(
                "argument {position} `{argument}` names an optimization level; the project \
                 verifies its units at `{}`, set by `optimization` in `click.project.json`",
                optimization.flag()
            ));
        }
        if FIXED_ARGUMENT_PREFIXES
            .iter()
            .any(|fixed| argument == fixed || (fixed.ends_with('=') && argument.starts_with(fixed)))
        {
            return Err(format!(
                "argument {position} `{argument}` is set by Click for every C++ unit"
            ));
        }
        if ACCEPTED_ARGUMENTS.contains(&argument.as_str())
            || argument.starts_with("--sysroot=")
            || argument.starts_with("-fmacro-prefix-map=")
            || (argument.starts_with("-W")
                && !["-Wa,", "-Wl,", "-Wp,"]
                    .iter()
                    .any(|pass| argument.starts_with(pass)))
        {
            continue;
        }
        if argument == "--sysroot" {
            if index == args.len() {
                return Err(format!(
                    "missing value after argument {position} `{argument}`"
                ));
            }
            crate::languages::compiler_process::check_operand(&args[index])?;
            index += 1;
            continue;
        }
        let Some(option) = VALUE_ARGUMENTS
            .iter()
            .find(|option| argument.starts_with(**option))
        else {
            return Err(format!(
                "unsupported C++ argument {position} `{argument}`; a unit accepts preprocessor \
                 inputs, `-funsigned-char`, `-fsigned-char`, `-ffreestanding`, and options \
                 affecting only code generation or diagnostics \
                 (`docs/reference/cli/capture.md#c-unit-arguments`)"
            ));
        };
        let value = if argument.len() == option.len() {
            if index == args.len() || args[index].is_empty() {
                return Err(format!(
                    "missing value after argument {position} `{argument}`"
                ));
            }
            crate::languages::compiler_process::check_operand(&args[index])?;
            index += 1;
            &args[index - 1]
        } else {
            &argument[option.len()..]
        };
        if matches!(*option, "-D" | "-U")
            && value.split(['=', '(']).next().unwrap_or(value).trim() == "__OPTIMIZE__"
        {
            return Err(format!(
                "argument {position} defines `__OPTIMIZE__`, which the optimization level sets"
            ));
        }
    }
    Ok(())
}

fn unit_scratch_directory(base: &Path, clock_stamp: u128) -> Result<PathBuf, String> {
    // Concurrent imports can observe one clock tick. Each owns its database
    // until cleanup, so a timestamp must never make two imports share it.
    static NEXT_IMPORT: AtomicU64 = AtomicU64::new(0);
    let sequence = NEXT_IMPORT.fetch_add(1, Ordering::Relaxed);
    let scratch = base.join(format!(
        "click-cpp-unit-{}-{clock_stamp}-{sequence}",
        std::process::id()
    ));
    // Claim this directory exclusively; never reuse another owner's files.
    fs::create_dir(&scratch).map_err(|error| format!("create `{}`: {error}", scratch.display()))?;
    Ok(scratch)
}

/// Exports every source of a project unit with the exporter at `exporter`:
/// the unit's lock entry, keyed by logical source, and the artifacts to write.
pub(crate) fn prepare_unit(
    unit: &UnitConfig,
    sources: &[UnitSource],
    exporter: &Path,
) -> Result<(Entry, Vec<(PathBuf, Vec<u8>)>), String> {
    if !exporter.is_absolute() {
        return Err("C++ exporter must be an absolute installation path".into());
    }
    let configs = sources
        .iter()
        .map(|s| unit.config(s))
        .collect::<Result<Vec<_>, _>>()?;
    let exporter = fs::canonicalize(exporter)
        .map_err(|error| format!("C++ exporter `{}`: {error}", exporter.display()))?;
    let working_directory = unit.working_directory()?;
    let roots = unit.roots()?;
    check_cpp_exporter_identity(&exporter, &working_directory)?;
    let resources = exporter_resource_directory(&exporter, &working_directory)?;
    let labels = PathLabels::new(&[
        ("$unit", roots[0].as_path()),
        ("$project", roots[1].as_path()),
        ("$clang-resource", resources.as_path()),
    ])?;
    let scratch = unit_scratch_directory(
        &std::env::temp_dir(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos(),
    )?;
    let result = (|| {
        let mut locks = BTreeMap::new();
        let mut artifacts = Vec::new();
        for (index, config) in configs.into_iter().enumerate() {
            let source = config.source;
            let database = scratch.join(format!("{index}/compile_commands.json"));
            let database_bytes = unit.compilation_database(source, &working_directory)?;
            write_file_atomically(&database, &database_bytes)?;
            let outputs = [artifact_path(config), unit.lock_path.clone()];
            let database_digest = hex_digest(
                labels
                    .to_portable(&String::from_utf8_lossy(&database_bytes))
                    .as_bytes(),
            );
            let (lock, artifact) = export(
                config,
                &ExportInputs {
                    exporter: &exporter,
                    compilation_database: &database,
                    working_directory: &working_directory,
                    outputs: &outputs,
                },
                database_digest,
            )
            .map_err(bounded_error)?;
            // The lock and artifact name the unit's own files by their root's
            // label, so they read the same from any checkout.
            let (mut lock, artifact) = relabel(&labels, &lock, &artifact, true)?;
            lock.prepared_roots = vec!["$unit".into(), "$project".into()];
            locks.insert(
                source.logical_source.clone(),
                (
                    lock,
                    envelope::Artifact {
                        path: source.artifact.clone(),
                        sha256: hex_digest(&artifact),
                        bytes: artifact.len(),
                    },
                ),
            );
            artifacts.push((outputs[0].clone(), artifact));
        }
        Ok((lock_entry(unit, locks)?, artifacts))
    })();
    let _ = fs::remove_dir_all(&scratch);
    result
}

/// Validate sources in sidecar order. Parse the shared lock only after the
/// first configuration has passed validation, preserving diagnostic order.
pub(crate) fn load_unit<'a>(
    unit: &UnitConfig,
    sources: impl Iterator<Item = (UnitSource, &'a str)>,
    lock: &serde_json::Value,
) -> Result<Vec<PreparedCppImport>, String> {
    let parsed = std::cell::LazyCell::new(|| -> Result<_, String> {
        let entry = Entry::parse(LANGUAGE_NAME, &unit.unit_name, lock)?;
        // The exporter decides what C++ it refuses, so a capture by an earlier
        // one is read again even when no input changed.
        if entry.frontend.identity != super::schema::frontend_profile_identity() {
            return Err(format!(
                "the project lock for unit `{}` was captured by a C++ front end other than this Click's; run `click capture` to prepare it again",
                unit.unit_name
            ));
        }
        let section = Section::deserialize(entry.section(LANGUAGE_NAME).expect("parsed for C++"))
            .map_err(|error| format!("parse the C++ lock section: {error}"))?;
        let matches_unit = entry.unit == unit.unit_digest || entry.unit == unit.capture_digest();
        Ok((entry, section, matches_unit))
    });
    sources
        .map(|(source, spelling)| {
            let config = unit.config(&source)?;
            let (entry, section, matches_unit) = parsed.as_ref().map_err(Clone::clone)?;
            let (lock, recorded) = entry_lock(entry, section, &source.logical_source)?;
            if !matches_unit {
                return Err(format!(
                    "the project lock for unit `{}` does not match its description in `click.project.json`; run `click capture` to prepare it again",
                    unit.unit_name
                ));
            }
            load_source(config, entry, lock, recorded, spelling)
        })
        .collect()
}

fn load_source(
    config: Config<'_>,
    entry: &Entry,
    lock: Lock,
    recorded: &envelope::Artifact,
    spelling: &str,
) -> Result<PreparedCppImport, String> {
    let Config { unit, source } = config;
    let artifact = read_stable(
        &artifact_path(config),
        MAX_ARTIFACT_BYTES,
        "C++ semantic artifact",
    )?;
    if recorded.bytes != artifact.len() || recorded.sha256 != hex_digest(&artifact) {
        return Err("C++ semantic artifact differs from the import lock; refresh it".into());
    }
    // Checked as recorded, the lock and artifact are then read with each
    // root's label replaced by the root's current location.
    let roots = unit.roots()?;
    let labels = PathLabels::new(&[
        ("$unit", roots[0].as_path()),
        ("$project", roots[1].as_path()),
        ("$clang-resource", Path::new(PINNED_RESOURCE_ROOT)),
    ])?;
    let (current, artifact) = relabel(&labels, &lock, &artifact, false)?;
    // The identity is checked after the inputs and artifact, so a changed
    // input is named before a mismatched identity.
    let export = load_locked(
        config,
        current,
        &unit.working_directory()?,
        artifact,
        &roots,
    )
    .map_err(bounded_error)?;
    Ok(PreparedCppImport {
        inner: Arc::new(PreparedInner {
            logical_source: spelling.to_owned(),
            identity: entry.checked_identity(LANGUAGE_NAME, &source.logical_source)?,
            export,
            interfaces: unit.interfaces.clone(),
            execution: Default::default(),
        }),
    })
}

#[cfg(test)]
mod unit_tests {
    use super::*;

    #[test]
    fn inspection_keeps_external_declarations_out_of_execution() {
        use crate::languages::PreparedProgram;
        use crate::project::{Project, UnitSelection};

        let root = crate::workspace_root().join("examples/multifile-cpp");
        let project = Project::load(&root.join(crate::project::FILE_NAME)).unwrap();
        let source = ("client.cpp".into(), Some(root.join("client.cpp")));
        let Some(UnitSelection::Program(PreparedProgram::Cpp(import))) =
            project.prepared_sources(&[source]).unwrap()
        else {
            panic!("expected the client translation unit");
        };
        let execution = import.prepared_execution().unwrap();
        let inspection = super::super::lower_import(&import).unwrap();
        let reachable = inspection.reachable_kernel_functions();
        assert_eq!(reachable.len(), 3);
        assert_eq!(execution.functions.len(), 4);
        assert_eq!(
            execution.functions[0].prelowered_kernel_function(),
            Some(inspection.kernel_function())
        );
        for (body, interface) in reachable.iter().zip(&execution.functions[1..]) {
            assert_eq!(body.name(), interface.name());
            // Only the inline helper is defined in this translation unit.
            assert_eq!(
                interface.prelowered_kernel_function(),
                (body.name() == "counter_limit").then_some(body)
            );
        }
    }

    /// A lock another front end wrote agrees with itself, so only comparing
    /// its front end with the current one refuses it.
    #[test]
    fn a_capture_by_another_front_end_is_refused() {
        use crate::project::Project;

        let example = crate::workspace_root().join("examples/multifile-cpp");
        let base = tempfile::tempdir().unwrap();
        let mut pending = vec![PathBuf::new()];
        while let Some(directory) = pending.pop() {
            fs::create_dir_all(base.path().join(&directory)).unwrap();
            for entry in fs::read_dir(example.join(&directory)).unwrap() {
                let entry = entry.unwrap();
                let relative = directory.join(entry.file_name());
                if entry.file_type().unwrap().is_dir() {
                    pending.push(relative);
                } else {
                    fs::copy(entry.path(), base.path().join(relative)).unwrap();
                }
            }
        }
        let load = || {
            let project = Project::load(&base.path().join(crate::project::FILE_NAME)).unwrap();
            let source = ("client.cpp".into(), Some(base.path().join("client.cpp")));
            project.prepared_sources(&[source]).map(|_| ())
        };
        let manifest = base.path().join(".click/captures/manifest.json");
        let captured_by = |identity: String| {
            let mut lock: serde_json::Value =
                serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
            for (name, unit) in lock["units"].as_object_mut().unwrap() {
                let entry = Entry::parse(LANGUAGE_NAME, name, &unit["lock"]).unwrap();
                let section = entry.section(LANGUAGE_NAME).unwrap().clone();
                let sources = entry
                    .sources
                    .iter()
                    .map(|(name, source)| {
                        let parts = SourceParts {
                            inputs: source.inputs.clone(),
                            artifact: source.artifact.clone(),
                        };
                        (name.clone(), parts)
                    })
                    .collect();
                let frontend = envelope::Frontend {
                    name: entry.frontend.name.clone(),
                    identity: identity.clone(),
                };
                let entry = Entry::new(LANGUAGE_NAME, entry.unit, frontend, sources, section);
                unit["lock"] = serde_json::to_value(entry).unwrap();
            }
            fs::write(&manifest, serde_json::to_vec(&lock).unwrap()).unwrap();
        };
        captured_by(super::super::schema::frontend_profile_identity());
        load().unwrap();
        captured_by(hex_digest(b"an earlier exporter"));
        let error = load().unwrap_err();
        assert!(
            error.contains("captured by a C++ front end other than this Click's"),
            "{error}"
        );
    }

    #[test]
    fn imports_at_one_clock_tick_keep_their_compilation_databases_independent() {
        let base = std::env::temp_dir().join(format!(
            "click-cpp-scratch-isolation-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        ));
        fs::create_dir(&base).unwrap();
        struct RemoveDirectory(PathBuf);
        impl Drop for RemoveDirectory {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let _guard = RemoveDirectory(base.clone());
        let first = unit_scratch_directory(&base, 17).unwrap();
        let first_database = first.join("compile_commands.json");
        fs::write(&first_database, b"first import").unwrap();
        let second = unit_scratch_directory(&base, 17).unwrap();
        fs::write(second.join("compile_commands.json"), b"second import").unwrap();
        let before_cleanup = fs::read(&first_database);
        fs::remove_dir_all(&second).unwrap();
        let after_cleanup = fs::read(&first_database);
        assert!(
            before_cleanup
                .as_deref()
                .is_ok_and(|bytes| bytes == b"first import")
                && after_cleanup
                    .as_deref()
                    .is_ok_and(|bytes| bytes == b"first import"),
            "one import changed another's database: before {before_cleanup:?}, after {after_cleanup:?}",
        );
    }

    /// A unit's preprocessor inputs under a prepared root are rechecked at
    /// the root's current location; inputs outside every root are pinned by
    /// their recorded digest and never read.
    #[test]
    fn rooted_preprocessor_inputs_follow_their_root_and_outside_inputs_stay_pinned() {
        let base = std::env::temp_dir().join(format!("click-cpp-rooted-{}", std::process::id()));
        let now = base.join("now");
        fs::create_dir_all(now.join("include")).unwrap();
        fs::write(now.join("include/local.h"), "int local;\n").unwrap();
        let prepared = PathBuf::from("/prepared/unit");
        let file = |path: &str| CppPreprocessorFile {
            accessed_path: path.into(),
            canonical_path: path.into(),
        };
        let files = vec![
            file("/prepared/unit/include/local.h"),
            file("/usr/include/stdint.h"),
        ];
        let locked = BTreeMap::from([
            (
                "/prepared/unit/include/local.h".to_string(),
                LockedPreprocessorFile {
                    canonical_path: "/prepared/unit/include/local.h".into(),
                    sha256: hex_digest(b"int local;\n"),
                },
            ),
            (
                "/usr/include/stdint.h".to_string(),
                LockedPreprocessorFile {
                    canonical_path: "/usr/include/stdint.h".into(),
                    sha256: hex_digest(b"not read"),
                },
            ),
        ]);
        let roots = [(prepared, now.clone())];
        let current = check_rooted_preprocessor_files(&files, &locked, &roots).unwrap();
        assert_eq!(
            current["/prepared/unit/include/local.h"].canonical_path,
            now.join("include/local.h").to_string_lossy()
        );
        assert_eq!(
            current["/usr/include/stdint.h"].canonical_path,
            "/usr/include/stdint.h"
        );

        fs::write(now.join("include/local.h"), "int changed;\n").unwrap();
        let error = check_rooted_preprocessor_files(&files, &locked, &roots).unwrap_err();
        assert!(
            error.contains("local.h") && error.contains("differs"),
            "{error}"
        );
        let error = check_rooted_preprocessor_files(&files[..1], &locked, &roots).unwrap_err();
        assert!(error.contains("inventory differs"), "{error}");
        let _ = fs::remove_dir_all(&base);
    }
}
