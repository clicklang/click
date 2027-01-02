//! Refresh runs the pinned exporter; ordinary loading only checks locked inputs.
use super::crate_inputs::{CrateConfig, SourceFiles};
use super::schema::RustExport;
use crate::languages::envelope::{self, Entry, SourceParts};
use crate::languages::inputs::{Leaf, hex_digest};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct PreparedRustImport {
    inner: Arc<Inner>,
}
#[derive(Debug)]
struct Inner {
    trust_counts: (usize, usize),
    interfaces: std::collections::BTreeSet<String>,
    loan_declarations: super::LoanDeclarations,
    export: RustExport,
    function_index: BTreeMap<String, Option<usize>>,
    identity: String,
    execution: crate::languages::ExecutionCache,
}
impl PreparedRustImport {
    /// Build script packages and procedural macro crates trusted at capture.
    pub fn build_trust_counts(&self) -> (usize, usize) {
        self.inner.trust_counts
    }
    /// Check a selected local-reference frontier against this immutable,
    /// locked compiler import. This evidence does not grant memory authority.
    pub fn certify_scalar_reference_end(
        &self,
        function_name: &str,
        borrow: super::borrow_frontiers::MirPoint,
        end: super::borrow_frontiers::MirPoint,
    ) -> Result<
        super::borrow_frontiers::CheckedScalarReferenceEnd<'_>,
        super::borrow_frontiers::FrontierRefusal,
    > {
        let index = self
            .inner
            .function_index
            .get(function_name)
            .and_then(|index| *index)
            .ok_or(super::borrow_frontiers::FrontierRefusal::UnsupportedBorrow)?;
        let function = &self.inner.export.functions[index];
        super::borrow_frontiers::certify_scalar_reference_end(
            function,
            &self.inner.identity,
            borrow,
            end,
        )
    }

    pub fn logical_source(&self) -> &str {
        &self.inner.export.logical_source
    }
    /// The same capture read as the file `source`, so that what is local to
    /// either file has the same identity in both and equality decides.
    pub(crate) fn read_as(&self, source: &str) -> Self {
        if self.logical_source() == source {
            return self.clone();
        }
        let mut export = self.inner.export.clone();
        source.clone_into(&mut export.logical_source);
        Self {
            inner: Arc::new(Inner {
                trust_counts: self.inner.trust_counts,
                interfaces: self.inner.interfaces.clone(),
                loan_declarations: self.inner.loan_declarations.clone(),
                function_index: self.inner.function_index.clone(),
                export,
                identity: self.inner.identity.clone(),
                execution: Default::default(),
            }),
        }
    }
    pub(super) fn loan_declarations(&self) -> &super::LoanDeclarations {
        &self.inner.loan_declarations
    }
    pub(super) fn assumes(&self, name: &str) -> bool {
        !self.inner.interfaces.is_empty()
            && self
                .inner
                .interfaces
                .contains(crate::languages::rust::names::display_rust_names(name).as_ref())
    }
    pub fn identity(&self) -> &str {
        &self.inner.identity
    }
    pub fn export(&self) -> &RustExport {
        &self.inner.export
    }
    pub(crate) fn prepared_execution(
        &self,
    ) -> Result<Arc<crate::languages::PreparedExecution>, String> {
        self.inner
            .execution
            .get_or_lower(|| super::prepare_execution(self))
    }
}
fn index_functions(export: &RustExport) -> BTreeMap<String, Option<usize>> {
    let mut index = BTreeMap::new();
    for (position, function) in export.functions.iter().enumerate() {
        index
            .entry(function.name.clone())
            .and_modify(|value| *value = None)
            .or_insert(Some(position));
    }
    index
}

#[cfg(any(test, feature = "test-support"))]
pub fn prepared_for_test(export: RustExport) -> Result<PreparedRustImport, String> {
    let import = PreparedRustImport {
        inner: Arc::new(Inner {
            trust_counts: (0, 0),
            interfaces: Default::default(),
            loan_declarations: Default::default(),
            function_index: index_functions(&export),
            export,
            identity: "charon-authority-test".into(),
            execution: Default::default(),
        }),
    };
    import.prepared_execution()?;
    Ok(import)
}

/// Resolved input paths and the effective crate description, including Cargo inputs.
struct Config<'a> {
    unit: &'a UnitConfig,
    source: &'a str,
    crate_config: Option<&'a CrateConfig>,
    root: PathBuf,
    source_path: PathBuf,
}

/// A Rust unit's section of its project lock entry: what the envelope's
/// common fields do not record (`crate::languages::envelope`).
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Section {
    #[serde(default, skip_serializing_if = "super::registry::BuildTrust::empty")]
    build_trust: super::registry::BuildTrust,
    schema: u32,
    /// The digest of the crate's source closure, which loading recomputes.
    source: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    frontend: Option<super::profile::FrontendIdentity>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    exporter: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    charon_driver: Option<String>,
    /// For a lock in the earlier schema, the semantic profile it was
    /// extracted under, which loading compares with the current one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    semantic_profile: Option<String>,
}

fn build_trust(c: Option<&super::crate_inputs::CrateConfig>) -> super::registry::BuildTrust {
    c.and_then(|c| c.registry.as_ref())
        .map(|r| r.build_trust.clone())
        .unwrap_or_default()
}

const LANGUAGE: &str = "rust";

fn lock_entry(
    unit: &UnitConfig,
    section: &Section,
    inputs: BTreeMap<String, String>,
    bytes: &[u8],
) -> Result<Entry, String> {
    let project = unit
        .project_file
        .parent()
        .ok_or("project file has no parent directory")?;
    let artifact = unit
        .artifact
        .strip_prefix(project)
        .map_err(|_| "a Rust artifact lies in its project".to_string())?
        .to_string_lossy()
        .into_owned();
    let frontend = match &section.frontend {
        Some(frontend) => hex_digest(serde_json::to_string(frontend).unwrap().as_bytes()),
        None => hex_digest(
            format!(
                "{}\n{}",
                section.exporter,
                section.charon_driver.as_deref().unwrap_or_default()
            )
            .as_bytes(),
        ),
    };
    Ok(Entry::new(
        LANGUAGE,
        unit.unit_digest.clone(),
        envelope::Frontend {
            name: "charon".into(),
            identity: frontend,
        },
        BTreeMap::from([(
            unit.source.clone(),
            SourceParts {
                inputs,
                artifact: envelope::Artifact {
                    path: artifact,
                    sha256: hex_digest(bytes),
                    bytes: bytes.len(),
                },
            },
        )]),
        serde_json::to_value(section).expect("a Rust lock section serializes"),
    ))
}

// The artifact schema is independent of the Rust lock's schema.
const LEGACY_LOCK_SCHEMA: u32 = 8;
const RELEASE_LOCK_SCHEMA: u32 = 9;
impl Section {
    /// Whether the front end that extracted the lock is the current one: the
    /// current release for a release lock, and for a lock in the earlier
    /// schema, the current semantic profile, which its entry records.
    fn frontend_matches(&self) -> bool {
        let semantic_profile = self.semantic_profile.as_deref();
        match (self.schema, &self.frontend) {
            (RELEASE_LOCK_SCHEMA, Some(frontend)) => {
                self.exporter.is_empty()
                    && self.charon_driver.is_none()
                    && semantic_profile.is_none()
                    && frontend == &super::profile::FrontendIdentity::current()
            }
            (LEGACY_LOCK_SCHEMA, None) => {
                self.charon_driver.is_some()
                    && semantic_profile == Some(super::profile::get().semantic_identity().as_str())
            }
            _ => false,
        }
    }
}

/// Reads a Rust input or artifact, which must itself be a regular file.
fn read(path: &Path, limit: usize) -> Result<Vec<u8>, String> {
    crate::languages::inputs::read_regular(path, limit, "Rust input", Leaf::Refuse)
}
fn local_file(root: &Path, name: &str) -> Result<PathBuf, String> {
    let path = Path::new(name);
    if path.components().count() != 1
        || !matches!(path.components().next(), Some(Component::Normal(_)))
    {
        return Err("Rust source/artifact must name files in the import directory".into());
    }
    Ok(root.join(path))
}
fn sources(c: &Config<'_>) -> Result<SourceFiles, String> {
    let root = &c.root;
    let Some(config) = c.crate_config else {
        return Ok(BTreeMap::from([(
            c.source.to_owned(),
            read(&c.source_path, 1 << 20)?,
        )]));
    };
    let mut files = BTreeMap::new();
    let mut total = 0;
    for name in &config.files {
        let path = super::crate_inputs::file(root, name)?;
        let bytes = read(&path, 1 << 20)?;
        total += bytes.len();
        if total > 4 << 20 {
            return Err("Rust crate source closure exceeds its byte bound".into());
        }
        files.insert(name.to_owned(), bytes);
    }
    if let Some(r) = &config.registry {
        r.check_script(root, &files)?;
        r.add_generated(&mut files)?;
    }
    Ok(files)
}
fn file_digests(files: &SourceFiles) -> BTreeMap<String, String> {
    files
        .iter()
        .map(|(name, bytes)| (name.clone(), hex_digest(bytes)))
        .collect()
}

fn source_digest(c: &Config<'_>, digests: &BTreeMap<String, String>) -> String {
    if c.crate_config.is_none() {
        return digests[c.source].clone();
    }
    // The profile hashes a sorted sequence of pairs.
    let hashes: Vec<_> = digests.iter().collect();
    hex_digest(
        format!(
            "{}\n{}",
            super::crate_inputs::PROFILE_ID,
            serde_json::to_string(&hashes).unwrap()
        )
        .as_bytes(),
    )
}
fn decode(bytes: &[u8], c: &Config<'_>, files: &SourceFiles) -> Result<RustExport, String> {
    super::charon::decode_with_interfaces(
        bytes,
        c.source,
        &files[c.source],
        c.crate_config,
        c.crate_config.map(|_| files),
        &c.unit.interfaces,
        &c.unit.loan_declarations,
    )
}
/// A Rust crate unit of a Click project, as `click.project.json` describes
/// it.
#[derive(Clone, Debug)]
pub(crate) struct UnitConfig {
    pub interfaces: std::collections::BTreeSet<String>,
    pub loan_declarations: super::LoanDeclarations,
    pub manifest: Option<super::registry::CargoUnit>,
    pub unit_name: String,
    /// The project file, re-read to detect a change during extraction.
    pub project_file: PathBuf,
    /// The digest of the unit's description, which its lock records.
    pub unit_digest: String,
    /// The unit's source root, absolute.
    pub root: PathBuf,
    /// The crate root, relative to the unit root.
    pub source: String,
    /// The crate description; without one, `source` is a single-file
    /// program.
    pub crate_config: Option<super::crate_inputs::CrateConfig>,
    /// The artifact's absolute path.
    pub artifact: PathBuf,
    pub lock_path: PathBuf,
}

impl UnitConfig {
    fn config<'a>(&'a self, cargo: Option<&'a CrateConfig>) -> Result<Config<'a>, String> {
        if !self.source.ends_with(".rs") {
            return Err("a Rust unit source must be a `.rs` crate root".into());
        }
        let unit_root = fs::canonicalize(&self.root)
            .map_err(|error| format!("resolve the root of unit `{}`: {error}", self.unit_name))?;
        let Some(crate_config) = cargo.or(self.crate_config.as_ref()) else {
            // A single-file program is read from its own directory.
            let relative = Path::new(&self.source);
            let root = unit_root.join(relative.parent().unwrap_or(Path::new("")));
            let name = relative
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or("a Rust unit source must name a file")?;
            return Ok(Config {
                unit: self,
                source: name,
                crate_config: None,
                source_path: local_file(&root, name)?,
                root,
            });
        };
        crate_config.validate(&self.source)?;
        for name in &crate_config.files {
            super::crate_inputs::file(&unit_root, name)?;
        }
        Ok(Config {
            unit: self,
            source: &self.source,
            crate_config: Some(crate_config),
            source_path: super::crate_inputs::file(&unit_root, &self.source)?,
            root: unit_root,
        })
    }
}

/// Extracts a project unit with the selected pinned Rust frontend: its lock entry and
/// the artifact to write.
pub(crate) fn prepare_unit(unit: &UnitConfig) -> Result<(Entry, Vec<(PathBuf, Vec<u8>)>), String> {
    let runtime = super::runtime::resolve()?;
    let cargo = unit
        .manifest
        .as_ref()
        .map(|manifest| super::registry::capture(&runtime, &unit.root, manifest, &unit.source))
        .transpose()?;
    let c = &unit.config(cargo.as_ref().map(|(config, _)| config))?;
    let build = cargo.as_ref().map(|(_, build)| build);
    let root = &c.root;
    let exporter = &runtime.executable;
    let source_files = sources(c)?;
    if let Some(build) = build {
        build.check(&source_files)?;
    }
    let driver = &runtime.driver;
    // Generated sources live in the capture and have no checkout path.
    let crate_files = source_files
        .keys()
        .filter(|name| {
            c.crate_config
                .is_none_or(|config| config.files.contains(name))
        })
        .map(|name| root.join(name))
        .collect::<Vec<_>>();
    crate::languages::inputs::reject_output_collisions(
        &[
            ("Rust artifact", &unit.artifact),
            ("Rust lock", &unit.lock_path),
        ],
        [
            ("exporter", exporter.as_path()),
            ("Charon driver", driver.as_path()),
            ("source", c.source_path.as_path()),
        ]
        .into_iter()
        .chain(
            crate_files
                .iter()
                .map(|path| ("crate file", path.as_path())),
        ),
    )?;
    let exporter_bytes = read(exporter, 128 << 20)?;
    let driver_bytes = read(driver, 128 << 20)?;
    let output_bytes = super::charon::extract_crate(
        &runtime,
        c.source_path.as_path(),
        root,
        c.crate_config,
        c.crate_config.map(|_| &source_files),
        &c.unit.interfaces,
        build,
    )?;
    if driver_bytes != read(driver, 128 << 20)? {
        return Err("Charon driver changed during extraction".into());
    }
    super::lowering::lower_with_types(
        &decode(&output_bytes, c, &source_files)?,
        None,
        &c.unit.loan_declarations,
    )?;
    if unit.unit_digest
        != crate::project::Project::load(&unit.project_file)?.unit_digest(&unit.unit_name)?
        || source_files != sources(c)?
        || exporter_bytes != read(exporter, 128 << 20)?
    {
        return Err("Rust inputs changed during compiler extraction".into());
    }
    let section = Section {
        build_trust: build_trust(c.crate_config),
        schema: RELEASE_LOCK_SCHEMA,
        frontend: Some(super::profile::FrontendIdentity::current()),
        charon_driver: None,
        source: source_digest(c, &file_digests(&source_files)),
        exporter: String::new(),
        semantic_profile: None,
    };
    let inputs = sources(c)?
        .into_iter()
        .filter(|(name, _)| {
            c.crate_config
                .is_none_or(|config| config.files.contains(name))
        })
        .map(|(name, bytes)| (name, hex_digest(&bytes)))
        .collect();
    let entry = lock_entry(unit, &section, inputs, &output_bytes)?;
    Ok((entry, vec![(unit.artifact.clone(), output_bytes)]))
}

/// Loads a project unit from its lock entry.
pub(crate) fn load_unit(
    unit: &UnitConfig,
    lock: &serde_json::Value,
    spelling: &str,
) -> Result<PreparedRustImport, String> {
    let cargo = unit
        .manifest
        .as_ref()
        .map(|manifest| {
            super::registry::locked(
                &read(&unit.artifact, 4 << 20)?,
                &manifest.path,
                &manifest.roots,
            )
        })
        .transpose()?;
    let c = unit.config(cargo.as_ref())?;
    let entry = Entry::parse(LANGUAGE, &unit.unit_name, lock)?;
    let section = Section::deserialize(entry.section(LANGUAGE).expect("parsed for Rust"))
        .map_err(|error| format!("parse the Rust lock section: {error}"))?;
    if section.build_trust != build_trust(c.crate_config) {
        return Err("Cargo build trust differs from the capture".into());
    }
    let recorded = entry.sources.get(&unit.source).ok_or_else(|| {
        format!(
            "the project lock has no source `{}`; run `click capture`",
            unit.source
        )
    })?;
    if entry.unit != unit.unit_digest {
        return Err(format!(
            "the project lock for unit `{}` does not match its description in `click.project.json`; run `click capture` to prepare it again",
            unit.unit_name
        ));
    }
    let artifact = read(&unit.artifact, 4 << 20)?;
    let files = sources(&c)?;
    let digests = file_digests(&files);
    let changed = section.source != source_digest(&c, &digests);
    if changed
        && let Some((name, _)) = recorded
            .inputs
            .iter()
            .find(|(name, expected)| digests.get(*name) != Some(*expected))
    {
        return Err(format!(
            "Rust source `{}` differs from its import lock; run `click capture`",
            c.root.join(name).display()
        ));
    }
    if !section.frontend_matches() || changed || recorded.artifact.sha256 != hex_digest(&artifact) {
        return Err("Rust import lock differs from its inputs; refresh it".into());
    }
    let mut export = decode(&artifact, &c, &files)?;
    // Validation precedes identity errors and uses the captured source name.
    // Only an alias needs a separate lowering for execution, since the
    // sidecar spelling becomes part of local and load identities.
    let identity = entry.checked_identity(LANGUAGE, &unit.source);
    let aliased = spelling != export.logical_source;
    if aliased || identity.is_err() {
        super::lowering::lower_with_types(&export, None, &unit.loan_declarations)?;
    }
    let identity = identity?;
    spelling.clone_into(&mut export.logical_source);
    let import = PreparedRustImport {
        inner: Arc::new(Inner {
            trust_counts: section.build_trust.counts(),
            interfaces: unit.interfaces.clone(),
            loan_declarations: unit.loan_declarations.clone(),
            function_index: index_functions(&export),
            export,
            identity,
            execution: Default::default(),
        }),
    };
    if !aliased {
        import.prepared_execution()?;
    }
    Ok(import)
}

/// Write the lock for an offline copy of the external adler2 project.
#[cfg(feature = "test-support")]
pub fn adler_lock(proofs: &Path, artifact: &[u8]) {
    let project_file = proofs.join(crate::project::FILE_NAME);
    let project = crate::project::Project::load(&project_file).unwrap();
    let unit = project.rust_unit("adler2").unwrap();
    let config = unit.config(None).unwrap();
    let inputs = file_digests(&sources(&config).unwrap());
    let section = Section {
        build_trust: build_trust(config.crate_config),
        schema: LEGACY_LOCK_SCHEMA,
        frontend: None,
        source: source_digest(&config, &inputs),
        exporter: hex_digest(b"charon"),
        charon_driver: Some(hex_digest(b"driver")),
        semantic_profile: Some(super::profile::get().semantic_identity()),
    };
    fs::write(
        proofs.join(crate::project::LOCK_NAME),
        serde_json::json!({"schema": 1, "units": {"adler2": {
            "language": "rust",
            "lock": lock_entry(&unit,&section,inputs,artifact)
            .unwrap()
        }}})
        .to_string(),
    )
    .unwrap();
}

#[cfg(test)]
mod unit_tests {
    use super::*;

    #[test]
    fn rust_entries_load_only_under_their_own_front_end() {
        assert_eq!(super::super::profile::get().identity, "click-rust-v1");
        let root = tempfile::tempdir().unwrap();
        let example = crate::workspace_root().join("design/charon-trial/gate-fixtures/basic");
        for name in ["borrow.rs", "click.project.json"] {
            fs::copy(example.join(name), root.path().join(name)).unwrap();
        }
        let artifact = ".click/captures/borrow/borrow.rs.ullbc";
        fs::create_dir_all(root.path().join(".click/captures/borrow")).unwrap();
        fs::copy(example.join(artifact), root.path().join(artifact)).unwrap();
        let bytes = fs::read(root.path().join(artifact)).unwrap();
        let project =
            crate::project::Project::load(&root.path().join("click.project.json")).unwrap();
        let unit = project.rust_unit("borrow").unwrap();
        let saved: serde_json::Value = serde_json::from_slice(
            &fs::read(example.join(".click/captures/manifest.json")).unwrap(),
        )
        .unwrap();
        let saved = saved["units"]["borrow"]["lock"].clone();
        // The committed entry is in the earlier schema and records the
        // semantic profile it was extracted under.
        let entry = Entry::parse(LANGUAGE, "borrow", &saved).unwrap();
        let mut lock = Section::deserialize(entry.section(LANGUAGE).unwrap()).unwrap();
        let semantic_profile = lock.semantic_profile.clone();
        assert_eq!(lock.schema, LEGACY_LOCK_SCHEMA);
        let aliased = load_unit(&unit, &saved, "alias.rs").unwrap();
        assert_eq!(aliased.logical_source(), "alias.rs");
        assert_eq!(aliased.identity(), entry.sources["borrow.rs"].identity);
        let encode = |lock: &Section| {
            serde_json::to_value(
                lock_entry(
                    &unit,
                    lock,
                    entry.sources["borrow.rs"].inputs.clone(),
                    &bytes,
                )
                .unwrap(),
            )
            .unwrap()
        };
        let reload = |lock: &Section| load_unit(&unit, &encode(lock), &unit.source);
        assert_eq!(encode(&lock), saved);
        let loaded = reload(&lock).unwrap();
        let validated = loaded.inner.execution.0.get().unwrap();
        assert!(Arc::ptr_eq(
            validated,
            &loaded.prepared_execution().unwrap()
        ));
        assert!(aliased.inner.execution.0.get().is_none());
        aliased.prepared_execution().unwrap();
        // Another semantic profile, or none, is refused, even in a self-consistent entry.
        for other in [Some("other".to_string()), None] {
            lock.semantic_profile = other;
            assert!(reload(&lock).unwrap_err().contains("lock differs"));
        }
        // A release entry loads only with the current release pins.
        lock.exporter.clear();
        lock.charon_driver = None;
        lock.schema = RELEASE_LOCK_SCHEMA;
        let frontend = super::super::profile::FrontendIdentity::current();
        lock.frontend = Some(frontend.clone());
        reload(&lock).unwrap();
        lock.semantic_profile = semantic_profile;
        assert!(reload(&lock).is_err());
        lock.semantic_profile = None;
        for field in [
            "click_version",
            "extractor_revision",
            "extractor_version",
            "compiler_commit",
            "profile",
        ] {
            let mut changed = serde_json::to_value(&frontend).unwrap();
            changed[field] = "different".into();
            lock.frontend = Some(serde_json::from_value(changed).unwrap());
            assert!(reload(&lock).is_err(), "{field}");
        }
        lock.frontend = Some(frontend);
        let release = encode(&lock);
        for (field, value) in [
            ("frontend", serde_json::Value::Null),
            ("exporter", "binary hash".into()),
            ("charon_driver", "binary hash".into()),
            ("schema", 8.into()),
        ] {
            let mut mixed = release.clone();
            mixed["rust"][field] = value;
            assert!(load_unit(&unit, &mixed, &unit.source).is_err(), "{field}");
        }
    }
}
