//! Click project configuration: the root `click.project.json`.
//!
//! The project file sits at a project's root and is found from any sidecar
//! beneath it as the nearest ancestor directory that contains one. Besides
//! the project's target and runtime, it declares the project's *units*: the
//! code under verification, each with a language, a source root and Click's
//! own description of how it is built. A unit's root may be the project
//! itself or an external tree the user manages, such as a git submodule;
//! Click reads it in place, imposes no layout or names on it, and never
//! writes into it. `click capture` prepares every unit into one lock
//! beside the project file, with the artifacts under `.click/captures/`, and
//! verification loads them offline.
//!
//! A sidecar selects a unit's source with an ordinary `verifying` path,
//! relative to the sidecar, that names a file the unit lists.
//!
//! A C unit lists translation units that its compiler preprocesses. A C++
//! unit lists logical sources and the functions selected from each; the
//! pinned exporter (`CLICK_CPP_EXPORTER`, else the installed C++ front end)
//! exports them at lock time
//! from a compilation database Click synthesizes from the unit's arguments.
//! A Rust unit is one crate, or a single-file program, and lists its root;
//! the pinned Rust front end extracts it at lock time, and a crate's `roots`
//! are the entry points every sidecar verifying it sees.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::languages::inputs::{Leaf, hex_digest};
use serde::Deserialize;

use crate::languages::PreparedProgram;
use crate::languages::c::compiler_import::{self, PreparedCImport, UnitConfig, UnitSource};
use crate::languages::c::target::{COptimization, CTarget};
use crate::languages::cpp::{self as cpp_import, CppExceptionBehavior, CppLibraryAssertion};
use crate::languages::rust::{self as rust_import, CrateConfig};

/// The project file's name.
pub const FILE_NAME: &str = "click.project.json";
/// The project-relative path of the capture manifest.
pub const LOCK_NAME: &str = ".click/captures/manifest.json";
/// The directory, beside the project file, that holds prepared artifacts.
pub const ARTIFACT_DIRECTORY: &str = ".click/captures";

const LOCK_SCHEMA: u32 = 1;
/// The target tag a C++ or Rust unit's digest binds; see
/// [`Project::unit_digest`].
const NON_C_DIGEST_TAG: &str = "x86_64-linux-userspace";
const MAX_PROJECT_FILE_BYTES: u64 = 1 << 20;
const MAX_LOCK_BYTES: u64 = 16 << 20;
const MAX_UNITS: usize = 256;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UnitJson {
    language: String,
    #[serde(default = "project_directory")]
    root: String,
    compiler: Option<String>,
    /// The only environment variables a C unit's compiler runs with.
    #[serde(default)]
    env: BTreeMap<String, String>,
    /// Retired spelling of `env`, refused with its replacement.
    #[serde(default)]
    environment: Option<serde_json::Value>,
    option_profile: Option<String>,
    /// Arguments every source of the unit is prepared with, before its own.
    #[serde(default)]
    args: Vec<String>,
    /// A Rust unit's crate description.
    #[serde(default, rename = "crate")]
    crate_config: Option<CrateConfig>,
    /// Whether a C++ unit is compiled with exceptions.
    exceptions: Option<bool>,
    /// Whether a C++ unit is compiled with RTTI.
    rtti: Option<bool>,
    #[serde(default)]
    sources: BTreeMap<String, SourceJson>,
    manifest: Option<String>,
    roots: Option<Vec<String>>,
    features: Option<Vec<String>>,
    default_features: Option<bool>,
}

/// The prepared inputs a sidecar selects from a project's units.
#[derive(Clone, Debug)]
pub enum UnitSelection {
    /// C translation units, one per `verifying` source.
    C(Vec<PreparedCImport>),
    /// One crate.
    Program(PreparedProgram),
}

#[derive(Clone, Copy)]
enum CaptureTool {
    Click,
    Cargo,
}

fn project_directory() -> String {
    ".".to_string()
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceJson {
    #[serde(default)]
    args: Vec<String>,
    projection: Option<String>,
    /// The translation unit when the logical source is a header
    /// it includes; by default the source itself.
    translation_unit: Option<String>,
    /// The functions a C++ source exports or a projected C source selects.
    #[serde(default)]
    functions: Vec<String>,
    /// The class templates of a C++ source verified once for every type
    /// argument, each with its type parameters' names: `Stack<T>`.
    #[serde(default)]
    templates: Vec<String>,
    /// A C++ source's locked header dependencies, relative to the unit root.
    #[serde(default)]
    dependencies: Vec<String>,
    #[serde(default)]
    library_assertions: Vec<CppLibraryAssertion>,
    exception_behavior: Option<CppExceptionBehavior>,
}

impl SourceJson {
    fn has_cpp_fields(&self) -> bool {
        !self.templates.is_empty()
            || !self.dependencies.is_empty()
            || !self.library_assertions.is_empty()
            || self.exception_behavior.is_some()
    }
}

#[derive(Clone, Debug)]
struct Unit {
    /// The unit's description as written, which its digest covers.
    description: serde_json::Value,
    spec: UnitJson,
}

/// A loaded `click.project.json`.
#[derive(Clone, Debug)]
pub struct Project {
    /// The project file, absolute and canonical.
    file: PathBuf,
    /// The project root: the project file's directory.
    root: PathBuf,
    target: CTarget,
    optimization: COptimization,
    units: BTreeMap<String, Unit>,
    interfaces: BTreeSet<String>,
}

struct SelectedSource<'a> {
    spelling: &'a str,
    path: &'a Path,
    unit: &'a str,
    relative: String,
}

impl Project {
    /// The project whose file is in `directory` or its nearest ancestor that
    /// has one, if any.
    pub fn find(directory: &Path) -> Result<Option<Self>, String> {
        match Self::root_of(directory)? {
            Some(root) => Self::load(&root.join(FILE_NAME)).map(Some),
            None => Ok(None),
        }
    }

    /// The root of the project `directory` belongs to: the directory itself
    /// or its nearest ancestor holding a project file, canonical. The file is
    /// not read.
    pub fn root_of(directory: &Path) -> Result<Option<PathBuf>, String> {
        let start = match fs::canonicalize(directory) {
            Ok(start) => start,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => {
                return Err(format!(
                    "failed to resolve `{}`: {error}",
                    directory.display()
                ));
            }
        };
        for candidate in start.ancestors() {
            let file = candidate.join(FILE_NAME);
            match fs::symlink_metadata(&file) {
                Ok(_) => return Ok(Some(candidate.to_path_buf())),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => {
                    return Err(format!("failed to inspect `{}`: {error}", file.display()));
                }
            }
        }
        Ok(None)
    }

    /// Loads the project file at `file`.
    pub fn load(file: &Path) -> Result<Self, String> {
        let file = fs::canonicalize(file)
            .map_err(|error| format!("failed to resolve `{}`: {error}", file.display()))?;
        let bytes = read_bounded(&file, MAX_PROJECT_FILE_BYTES, "project file")?;
        let value: serde_json::Value = serde_json::from_slice(&bytes).map_err(|error| {
            format!("invalid Click project config `{}`: {error}", file.display())
        })?;
        let setting = |key: &str| match value.get(key) {
            None => Ok(None),
            Some(setting) => setting
                .as_str()
                .map(Some)
                .ok_or_else(|| format!("`{key}` in `{}` must be a string", file.display())),
        };
        let target = CTarget::from_parts(setting("target")?, setting("mode")?)
            .map_err(|error| format!("{error} in `{}`", file.display()))?;
        let optimization = COptimization::from_setting(setting("optimization")?)
            .map_err(|error| format!("{error} in `{}`", file.display()))?;
        let mut units = BTreeMap::new();
        if let Some(described) = value.get("units") {
            let described = described
                .as_object()
                .ok_or_else(|| format!("`units` in `{}` must be an object", file.display()))?;
            if described.len() > MAX_UNITS {
                return Err(format!(
                    "`{}` declares more than {MAX_UNITS} units",
                    file.display()
                ));
            }
            for (name, description) in described {
                validate_unit_name(name)?;
                let mut spec = UnitJson::deserialize(description)
                    .map_err(|error| format!("unit `{name}` in `{}`: {error}", file.display()))?;
                if let Some(manifest) = &spec.manifest {
                    if spec.language != "rust"
                        || spec.crate_config.is_some()
                        || spec.roots.is_none()
                        || !spec.sources.is_empty()
                    {
                        return Err(format!(
                            "unit `{name}`: Rust manifest units require `roots` and infer `sources` and `crate`"
                        ));
                    }
                    if let Some(features) = &spec.features {
                        rust_import::CargoUnit::validate_features(features)
                            .map_err(|e| format!("unit `{name}`: {e}"))?;
                    }
                    let root = file.parent().unwrap().join(&spec.root);
                    let source = rust_import::manifest_source(&root, manifest)?;
                    spec.sources.insert(source, SourceJson::default());
                } else if spec.roots.is_some()
                    || spec.features.is_some()
                    || spec.default_features.is_some()
                    || spec
                        .crate_config
                        .as_ref()
                        .is_some_and(|c| c.registry.is_some())
                {
                    return Err(format!(
                        "unit `{name}`: use a Rust `manifest` for Cargo resolution"
                    ));
                }
                validate_unit(name, &spec)?;
                units.insert(
                    name.clone(),
                    Unit {
                        description: description.clone(),
                        spec,
                    },
                );
            }
        }
        let root = file
            .parent()
            .ok_or("project file has no parent directory")?
            .to_path_buf();
        Ok(Self {
            file,
            root,
            target,
            optimization,
            units,
            interfaces: BTreeSet::new(),
        })
    }

    pub(crate) fn set_interfaces(&mut self, interfaces: BTreeSet<String>) {
        self.interfaces = interfaces;
    }

    /// The project root: the directory of the project file.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Whether the project declares any units.
    pub fn has_units(&self) -> bool {
        !self.units.is_empty()
    }

    fn lock_path(&self) -> PathBuf {
        self.root.join(LOCK_NAME)
    }

    /// The digest of unit `name`'s description and the project target it is
    /// prepared for. A unit's lock entry records it.
    pub(crate) fn unit_digest(&self, name: &str) -> Result<String, String> {
        let unit = self
            .units
            .get(name)
            .ok_or_else(|| format!("`{}` has no unit `{name}`", self.file.display()))?;
        let data = if unit.spec.language == "c" {
            serde_json::to_vec(&serde_json::json!({
                "target": CTarget::TRIPLE,
                "mode": self.target.mode(),
                "optimization": self.optimization.flag(),
                "unit": unit.description,
            }))
        } else if unit.spec.language == "c++" {
            // A C++ unit is prepared for its own fixed target at the
            // project's optimization level.
            serde_json::to_vec(&serde_json::json!({
                "target": NON_C_DIGEST_TAG,
                "optimization": self.optimization.flag(),
                "unit": unit.description,
            }))
        } else {
            // Rust units are prepared for their own fixed target, so the C
            // target and mode leave them alone. The tag is the one their
            // locks were first written with, kept so those locks stay valid.
            serde_json::to_vec(&serde_json::json!({
                "target": NON_C_DIGEST_TAG,
                "unit": unit.description,
            }))
        }
        .expect("a unit description serializes");
        Ok(hex_digest(&data))
    }

    pub(crate) fn c_unit(&self, name: &str) -> Result<UnitConfig, String> {
        let unit = &self.units[name];
        let compiler = unit.spec.compiler.as_ref().ok_or_else(|| {
            format!(
                "C unit `{name}` needs a `compiler`; plain C that Click preprocesses itself needs no unit"
            )
        })?;
        // A header contributes roots to the compilation that included it.
        // Keep one artifact, argument vector and linkage domain per C file.
        let mut headers = BTreeMap::<&str, Vec<String>>::new();
        for (path, source) in &unit.spec.sources {
            if let Some(owner) = source.translation_unit.as_deref() {
                let roots = headers.entry(owner).or_default();
                if source.functions.is_empty() {
                    roots.push(format!("{path}:*"));
                } else {
                    roots.extend(source.functions.iter().map(|name| format!("{path}:{name}")));
                }
            }
        }
        Ok(UnitConfig {
            project_file: self.file.clone(),
            lock_path: self.lock_path(),
            unit_name: name.to_string(),
            unit_digest: self.unit_digest(name)?,
            target: self.target,
            optimization: self.optimization,
            compiler: PathBuf::from(compiler),
            root: unit.spec.root.clone(),
            environment: unit.spec.env.clone(),
            option_profile: unit.spec.option_profile.clone(),
            sources: unit
                .spec
                .sources
                .iter()
                .filter(|(_, source)| source.translation_unit.is_none())
                .map(|(path, source)| UnitSource {
                    path: path.clone(),
                    args: unit.spec.args.iter().chain(&source.args).cloned().collect(),
                    artifact: format!("{ARTIFACT_DIRECTORY}/{name}/{path}.i"),
                    projection: source.projection.clone(),
                    functions: source
                        .functions
                        .iter()
                        .cloned()
                        .chain(headers.remove(path.as_str()).unwrap_or_default())
                        .collect(),
                })
                .collect(),
        })
    }

    pub(crate) fn rust_unit(&self, name: &str) -> Result<rust_import::UnitConfig, String> {
        let unit = &self.units[name];
        let source = unit
            .spec
            .sources
            .keys()
            .next()
            .expect("a validated Rust unit lists its crate root")
            .clone();
        Ok(rust_import::UnitConfig {
            interfaces: self.interfaces.clone(),
            unit_name: name.to_string(),
            project_file: self.file.clone(),
            unit_digest: self.unit_digest(name)?,
            root: self.root.join(&unit.spec.root),
            artifact: self
                .root
                .join(format!("{ARTIFACT_DIRECTORY}/{name}/{source}.ullbc")),
            source,
            crate_config: unit.spec.crate_config.clone(),
            manifest: unit
                .spec
                .manifest
                .as_ref()
                .map(|path| rust_import::CargoUnit {
                    path: path.clone(),
                    roots: unit
                        .spec
                        .roots
                        .clone()
                        .expect("manifest roots checked at load"),
                    features: unit.spec.features.clone().unwrap_or_default(),
                    default_features: unit.spec.default_features.unwrap_or(true),
                }),
            lock_path: self.lock_path(),
        })
    }

    pub(crate) fn cpp_unit(
        &self,
        name: &str,
    ) -> Result<(cpp_import::UnitConfig, Vec<cpp_import::UnitSource>), String> {
        let unit = &self.units[name];
        let config = cpp_import::UnitConfig {
            interfaces: self.interfaces.clone(),
            unit_name: name.to_string(),
            project_root: self.root.clone(),
            unit_digest: self.unit_digest(name)?,
            root: self.root.join(&unit.spec.root),
            exceptions: unit.spec.exceptions.unwrap_or(false),
            rtti: unit.spec.rtti.unwrap_or(false),
            optimization: self.optimization,
            args: unit.spec.args.clone(),
            lock_path: self.lock_path(),
        };
        let sources = unit
            .spec
            .sources
            .iter()
            .map(|(path, source)| cpp_import::UnitSource {
                logical_source: path.clone(),
                translation_unit: source
                    .translation_unit
                    .clone()
                    .unwrap_or_else(|| path.clone()),
                functions: source.functions.clone(),
                dependencies: source.dependencies.clone(),
                library_assertions: source.library_assertions.clone(),
                exception_behavior: source.exception_behavior.unwrap_or_default(),
                args: source.args.clone(),
                templates: source.templates.clone(),
                artifact: format!("{ARTIFACT_DIRECTORY}/{name}/{path}.click-cpp.json"),
            })
            .collect();
        Ok((config, sources))
    }

    /// Prepares every unit and writes the project lock and its artifacts.
    pub fn lock(&self) -> Result<(), String> {
        self.lock_with_cpp_exporter(None)
    }

    /// Prepares every unit as [`Project::lock`] does, running C++ units with
    /// `cpp_exporter` when given instead of `CLICK_CPP_EXPORTER`.
    pub fn lock_with_cpp_exporter(&self, cpp_exporter: Option<&Path>) -> Result<(), String> {
        self.write_captures(None, cpp_exporter, CaptureTool::Click)
    }

    /// Captures the configured compilations of the given paths.
    pub fn capture_sources(&self, paths: &[PathBuf]) -> Result<(), String> {
        self.capture_paths(paths, CaptureTool::Click)
    }

    pub(crate) fn capture_manifest(&self, paths: &[PathBuf]) -> Result<(), String> {
        if paths.len() != 1 {
            return Err("cargo click capture needs one Rust manifest unit".into());
        }
        self.capture_paths(paths, CaptureTool::Cargo)
    }

    fn capture_paths(&self, paths: &[PathBuf], tool: CaptureTool) -> Result<(), String> {
        let mut selected = BTreeMap::<String, BTreeSet<String>>::new();
        for path in paths {
            let canonical = fs::canonicalize(path)
                .map_err(|error| format!("resolve source `{}`: {error}", path.display()))?;
            let (unit, source) = self.unit_source(&canonical).ok_or_else(|| {
                format!(
                    "no unit of `{}` lists `{}`",
                    self.file.display(),
                    path.display()
                )
            })?;
            selected.entry(unit.to_owned()).or_default().insert(source);
        }
        self.write_captures(Some(&selected), None, tool)
    }

    fn write_captures(
        &self,
        selected: Option<&BTreeMap<String, BTreeSet<String>>>,
        cpp_exporter: Option<&Path>,
        tool: CaptureTool,
    ) -> Result<(), String> {
        if !self.has_units() {
            return Err(format!(
                "`{}` declares no units to prepare",
                self.file.display()
            ));
        }
        // Serialize manifest updates by captures in the same project.
        let config_file = fs::File::open(&self.file).map_err(|error| error.to_string())?;
        config_file
            .lock()
            .map_err(|error| format!("lock capture project: {error}"))?;
        let mut entries =
            if selected.is_some() && self.lock_path().try_exists().map_err(|e| e.to_string())? {
                self.read_lock()?["units"]
                    .as_object()
                    .cloned()
                    .ok_or("capture manifest has no units")?
            } else {
                serde_json::Map::new()
            };
        let wanted = |name: &str, source: &str| {
            selected.is_none_or(|units| {
                units
                    .get(name)
                    .is_some_and(|sources| sources.contains(source))
            })
        };
        let mut artifacts = Vec::new();
        for (name, unit) in &self.units {
            if selected.is_some_and(|units| !units.contains_key(name)) {
                continue;
            }
            match (tool, unit.spec.manifest.is_some()) {
                (CaptureTool::Click, true) => {
                    return Err(format!(
                        "unit `{name}` requires a Cargo build. In a trusted checkout run `cargo click capture <sidecar.click>`"
                    ));
                }
                (CaptureTool::Cargo, false) => {
                    return Err(format!("unit `{name}` is not a Rust manifest unit"));
                }
                _ => {}
            }
            let (language, mut lock, unit_artifacts) = match unit.spec.language.as_str() {
                "c++" => {
                    let (config, mut sources) = self.cpp_unit(name)?;
                    sources.retain(|source| wanted(name, &source.logical_source));
                    let exporter = match cpp_exporter {
                        Some(exporter) => exporter.as_os_str().to_owned(),
                        None => crate::languages::cpp::runtime::resolve_exporter()
                            .map_err(|error| format!("prepare C++ unit `{name}`: {error}"))?
                            .into_os_string(),
                    };
                    for source in &sources {
                        create_parent(&self.root.join(&source.artifact))?;
                    }
                    let (lock, artifacts) =
                        cpp_import::prepare_unit(&config, &sources, Path::new(&exporter))
                            .map_err(|error| format!("unit `{name}`: {error}"))?;
                    ("c++", lock, artifacts)
                }
                "rust" => {
                    let unit = self.rust_unit(name)?;
                    create_parent(&unit.artifact)?;
                    let (lock, artifacts) = rust_import::prepare_unit(&unit)
                        .map_err(|error| format!("unit `{name}`: {error}"))?;
                    ("rust", lock, artifacts)
                }
                _ => {
                    let mut unit = self.c_unit(name)?;
                    unit.sources.retain(|source| wanted(name, &source.path));
                    for source in &unit.sources {
                        create_parent(&self.root.join(&source.artifact))?;
                    }
                    let (lock, artifacts) = compiler_import::prepare_unit(&unit)
                        .map_err(|error| format!("unit `{name}`: {error}"))?;
                    ("c", lock, artifacts)
                }
            };
            if let Some(previous) = entries.get(name).filter(|old| old["language"] == language) {
                use crate::languages::envelope::Entry;
                let next = Entry::parse(language, name, &lock)?;
                let old = Entry::parse(language, name, &previous["lock"])?;
                lock = serde_json::to_value(next.retain_other_sources(language, old)?)
                    .map_err(|error| error.to_string())?;
            }
            entries.insert(
                name.clone(),
                serde_json::json!({ "language": language, "lock": lock }),
            );
            artifacts.extend(unit_artifacts);
        }
        let lock = serde_json::json!({ "schema": LOCK_SCHEMA, "units": entries });
        let mut encoded = serde_json::to_vec_pretty(&lock)
            .map_err(|error| format!("encode project lock: {error}"))?;
        encoded.push(b'\n');
        if encoded.len() as u64 > MAX_LOCK_BYTES {
            return Err("project lock exceeds its 16 MiB limit".into());
        }
        for (path, bytes) in &artifacts {
            crate::cli::write_file_atomically(path, bytes)?;
        }
        create_parent(&self.lock_path())?;
        crate::cli::write_file_atomically(&self.lock_path(), &encoded)
    }

    fn selected_sources<'a>(
        &'a self,
        requested: &'a [(String, Option<PathBuf>)],
    ) -> Result<Vec<SelectedSource<'a>>, String> {
        let mut selected = Vec::with_capacity(requested.len());
        let mut unlisted = Vec::new();
        for (spelling, path) in requested {
            let source = path.as_deref().and_then(|path| {
                let (unit, relative) = self.unit_source(path)?;
                Some(SelectedSource {
                    spelling,
                    path,
                    unit,
                    relative,
                })
            });
            match source {
                Some(source) => selected.push(source),
                None => unlisted.push(spelling.as_str()),
            }
        }
        if selected.is_empty() {
            return Ok(selected);
        }
        if let Some(spelling) = unlisted.first() {
            return Err(format!(
                "`verifying \"{spelling}\"` names no source of a unit in `{}`, but the sidecar's other sources are unit sources; list it in a unit",
                self.file.display()
            ));
        }
        let mut seen = BTreeSet::new();
        for source in &selected {
            if self.units[source.unit].spec.language == "c"
                && !seen.insert((source.unit, &source.relative))
            {
                return Err(format!(
                    "select C translation unit `{}` only once, through its source or one included header",
                    source.relative
                ));
            }
        }
        if selected.len() > 1
            && let Some(source) = selected
                .iter()
                .find(|source| self.units[source.unit].spec.language != "c")
        {
            let SelectedSource { spelling, unit, .. } = source;
            let language = &self.units[*unit].spec.language;
            if language != "c++" {
                return Err(format!(
                    "`verifying \"{spelling}\"` selects a source of {language} unit `{unit}`, which a sidecar verifies on its own"
                ));
            }
            // Several sources of one C++ unit link into one program.
            if let Some(other) = selected.iter().find(|other| other.unit != *unit) {
                return Err(format!(
                    "`verifying \"{}\"` selects a source outside C++ unit `{unit}`, whose sources `verifying \"{spelling}\"` links; a sidecar links the sources of one C++ unit",
                    other.spelling
                ));
            }
        }
        Ok(selected)
    }

    /// The prepared inputs a sidecar's `verifying` declarations select, given
    /// as `(spelling, canonical path)` pairs, or `None` when no unit lists any
    /// of them.
    pub fn prepared_sources(
        &self,
        requested: &[(String, Option<PathBuf>)],
    ) -> Result<Option<UnitSelection>, String> {
        let selected = self.selected_sources(requested)?;
        self.load_selected_sources(&selected)
    }

    fn load_selected_sources(
        &self,
        selected: &[SelectedSource<'_>],
    ) -> Result<Option<UnitSelection>, String> {
        let Some(first) = selected.first() else {
            return Ok(None);
        };
        let lock = self.read_lock()?;
        let program: PreparedProgram = match self.units[first.unit].spec.language.as_str() {
            "c++" if selected.len() > 1 => {
                let sources = selected
                    .iter()
                    .map(|source| {
                        Ok(self
                            .load_cpp_unit(source.unit, &source.relative, &lock)?
                            .named(source.spelling))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                cpp_import::LinkedCppProgram::new(sources).into()
            }
            "c++" => self
                .load_cpp_unit(first.unit, &first.relative, &lock)?
                .named(first.spelling)
                .into(),
            "rust" => self
                .load_rust_unit(first.unit, &lock)?
                .named(first.spelling)
                .into(),
            _ => {
                let mut selected_by_unit = BTreeMap::<&str, BTreeSet<&str>>::new();
                for source in selected {
                    selected_by_unit
                        .entry(source.unit)
                        .or_default()
                        .insert(&source.relative);
                }
                let mut loaded = BTreeMap::new();
                for (unit, sources) in selected_by_unit {
                    for import in self.load_c_unit(unit, &sources, &lock)? {
                        loaded.insert((unit, import.logical_source().to_owned()), import);
                    }
                }
                return Ok(Some(UnitSelection::C(
                    selected
                        .iter()
                        .map(|source| {
                            loaded[&(source.unit, source.relative.clone())].named(source.spelling)
                        })
                        .collect(),
                )));
            }
        };
        Ok(Some(UnitSelection::Program(program)))
    }

    /// Loads current captures and refreshes just the requested stale inputs.
    pub fn prepared_sources_with_refresh(
        &self,
        requested: &[(String, Option<PathBuf>)],
    ) -> Result<Option<UnitSelection>, String> {
        let selected = self.selected_sources(requested)?;
        let original_error = match self.load_selected_sources(&selected) {
            Ok(inputs) => return Ok(inputs),
            Err(error) => error,
        };
        if selected
            .iter()
            .any(|s| self.units[s.unit].spec.manifest.is_some())
        {
            return Err(format!(
                "{original_error}\nClick cannot refresh a Cargo build. In a trusted checkout run `cargo click capture <sidecar.click>`"
            ));
        }
        let mut stale = BTreeMap::<String, BTreeSet<String>>::new();
        for source in &selected {
            if selected.len() > 1
                && self
                    .load_selected_sources(std::slice::from_ref(source))
                    .is_ok()
            {
                continue;
            }
            if stale
                .entry(source.unit.to_owned())
                .or_default()
                .insert(source.relative.clone())
            {
                let path = source.path;
                eprintln!(
                    "click: refreshing capture for `{}`",
                    path.strip_prefix(&self.root).unwrap_or(path).display()
                );
            }
        }
        if stale.is_empty() {
            return Err(original_error);
        }
        self.write_captures(Some(&stale), None, CaptureTool::Click)?;
        self.load_selected_sources(&selected)
    }

    /// Whether a unit lists any of the requested sources.
    pub fn lists_any(&self, requested: &[(String, Option<PathBuf>)]) -> bool {
        requested
            .iter()
            .filter_map(|(_, path)| path.as_deref())
            .any(|path| self.unit_source(path).is_some())
    }

    /// The unit that lists the file at canonical `path`, with its path in the
    /// unit.
    fn unit_source(&self, path: &Path) -> Option<(&str, String)> {
        for (name, unit) in &self.units {
            let root = self.root.join(&unit.spec.root);
            let Ok(root) = fs::canonicalize(&root) else {
                continue;
            };
            let Ok(relative) = path.strip_prefix(&root) else {
                continue;
            };
            let relative = relative.to_string_lossy().replace('\\', "/");
            if let Some(source) = unit.spec.sources.get(&relative) {
                if unit.spec.language == "c"
                    && let Some(owner) = &source.translation_unit
                {
                    return Some((name.as_str(), owner.clone()));
                }
                return Some((name.as_str(), relative));
            }
        }
        None
    }

    fn read_lock(&self) -> Result<serde_json::Value, String> {
        let path = self.lock_path();
        if !path.exists() {
            return Err(format!(
                "project `{}` has no lock; run `click capture {}`",
                self.root.display(),
                self.root.display()
            ));
        }
        let bytes = read_bounded(&path, MAX_LOCK_BYTES, "project lock")?;
        let lock: serde_json::Value = serde_json::from_slice(&bytes)
            .map_err(|error| format!("parse project lock `{}`: {error}", path.display()))?;
        if lock.get("schema").and_then(serde_json::Value::as_u64) != Some(u64::from(LOCK_SCHEMA)) {
            return Err(format!(
                "project lock `{}` has an unsupported schema",
                path.display()
            ));
        }
        Ok(lock)
    }

    /// The lock entry of unit `name`, which must be of `language`.
    fn lock_entry<'l>(
        &self,
        name: &str,
        language: &str,
        lock: &'l serde_json::Value,
    ) -> Result<&'l serde_json::Value, String> {
        let entry = lock
            .get("units")
            .and_then(|units| units.get(name))
            .ok_or_else(|| {
                format!(
                    "the project lock has no entry for unit `{name}`; run `click capture {}`",
                    self.root.display()
                )
            })?;
        if entry.get("language").and_then(serde_json::Value::as_str) != Some(language) {
            return Err(format!(
                "the project lock entry for unit `{name}` is not a `{language}` unit; run `click capture {}`",
                self.root.display()
            ));
        }
        entry
            .get("lock")
            .ok_or_else(|| format!("the project lock entry for unit `{name}` has no lock"))
    }

    fn load_c_unit(
        &self,
        name: &str,
        sources: &BTreeSet<&str>,
        lock: &serde_json::Value,
    ) -> Result<Vec<PreparedCImport>, String> {
        let unit_lock = self.lock_entry(name, "c", lock)?;
        let mut unit = self.c_unit(name)?;
        unit.sources
            .retain(|source| sources.contains(source.path.as_str()));
        compiler_import::load_unit(&unit, unit_lock)
            .map_err(|error| format!("unit `{name}`: {error}"))
    }

    fn load_cpp_unit(
        &self,
        name: &str,
        logical_source: &str,
        lock: &serde_json::Value,
    ) -> Result<cpp_import::PreparedCppImport, String> {
        let unit_lock = self.lock_entry(name, "c++", lock)?;
        let (config, sources) = self.cpp_unit(name)?;
        let source = sources
            .iter()
            .find(|source| source.logical_source == logical_source)
            .expect("the unit lists the selected source");
        cpp_import::load_unit(&config, source, unit_lock)
            .map_err(|error| format!("unit `{name}`: {error}"))
    }

    fn load_rust_unit(
        &self,
        name: &str,
        lock: &serde_json::Value,
    ) -> Result<rust_import::PreparedRustImport, String> {
        let unit_lock = self.lock_entry(name, "rust", lock)?;
        rust_import::load_unit(&self.rust_unit(name)?, unit_lock)
            .map_err(|error| format!("unit `{name}`: {error}"))
    }
}

fn validate_unit_name(name: &str) -> Result<(), String> {
    if name.is_empty()
        || name.len() > 64
        || !name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        return Err(format!(
            "unit name `{name}` must be 1 to 64 ASCII letters, digits, `_` or `-`"
        ));
    }
    Ok(())
}

fn validate_unit(name: &str, unit: &UnitJson) -> Result<(), String> {
    if unit.environment.is_some() {
        return Err(format!(
            "unit `{name}` names its compiler's variables in `environment`, which is now `env`; rename the field"
        ));
    }
    match unit.language.as_str() {
        "c" => {
            if unit.crate_config.is_some() || unit.exceptions.is_some() || unit.rtti.is_some() {
                return Err(format!(
                    "C unit `{name}` takes no `crate`, `exceptions` or `rtti`"
                ));
            }
            if unit.sources.values().any(SourceJson::has_cpp_fields) {
                return Err(format!(
                    "C unit `{name}` sources take only `args`, `projection`, `translation_unit` and `functions`"
                ));
            }
            for (path, source) in &unit.sources {
                if source.functions.iter().any(|f| f.contains(':') || f == "*") {
                    return Err(format!(
                        "C unit `{name}` source `{path}` needs bare C function names"
                    ));
                }
                if let Some(owner) = &source.translation_unit {
                    let Some(primary) = unit.sources.get(owner) else {
                        return Err(format!(
                            "C unit `{name}` header `{path}` names unlisted translation unit `{owner}`"
                        ));
                    };
                    if primary.translation_unit.is_some()
                        || primary.projection.as_deref()
                            != Some(crate::languages::c::projection::DEPENDENCY_CLOSURE)
                    {
                        return Err(format!(
                            "C header `{path}` needs a primary translation unit with `projection: dependency-closure`"
                        ));
                    }
                    if !source.args.is_empty()
                        || source.projection.is_some()
                        || path.contains([':', '*'])
                    {
                        return Err(format!(
                            "C header `{path}` takes only `translation_unit` and optional `functions`, with no `:` or `*` in its path"
                        ));
                    }
                } else if !source.functions.is_empty()
                    && source.projection.as_deref()
                        != Some(crate::languages::c::projection::DEPENDENCY_CLOSURE)
                {
                    return Err(format!(
                        "C unit `{name}` source `{path}`: `functions` requires `projection: dependency-closure`"
                    ));
                }
            }
        }
        "c++" => {
            if unit.crate_config.is_some()
                || unit.compiler.is_some()
                || !unit.env.is_empty()
                || unit.option_profile.is_some()
            {
                return Err(format!(
                    "C++ unit `{name}` takes no `crate`, `compiler`, `env` or `option_profile`; the pinned exporter prepares it"
                ));
            }
            for (path, source) in &unit.sources {
                if source.functions.is_empty() || source.projection.is_some() {
                    return Err(format!(
                        "C++ unit `{name}` source `{path}` lists its `functions` and takes no `projection`"
                    ));
                }
            }
        }
        "rust" => {
            if unit.compiler.is_some()
                || !unit.env.is_empty()
                || unit.option_profile.is_some()
                || !unit.args.is_empty()
                || unit.exceptions.is_some()
                || unit.rtti.is_some()
            {
                return Err(format!(
                    "Rust unit `{name}` takes no `compiler`, `env`, `option_profile`, `args`, `exceptions` or `rtti`; the pinned Charon prepares it"
                ));
            }
            if unit.sources.len() != 1
                || unit.sources.values().any(|source| {
                    !source.args.is_empty()
                        || source.projection.is_some()
                        || !source.functions.is_empty()
                        || source.translation_unit.is_some()
                        || source.has_cpp_fields()
                })
            {
                return Err(format!(
                    "Rust unit `{name}` lists exactly its crate root in `sources`, with no arguments"
                ));
            }
        }
        other => return Err(format!("unit `{name}` has unsupported language `{other}`")),
    }
    if unit.root.is_empty() {
        return Err(format!("unit `{name}` has an empty `root`"));
    }
    if unit.sources.is_empty() {
        return Err(format!("unit `{name}` lists no sources"));
    }
    for path in unit.sources.keys() {
        let relative = Path::new(path);
        if path.is_empty()
            || path.contains('\\')
            || relative
                .components()
                .any(|component| !matches!(component, std::path::Component::Normal(_)))
        {
            return Err(format!(
                "unit `{name}` source `{path}` must be a relative path inside the unit root"
            ));
        }
    }
    Ok(())
}

fn create_parent(path: &Path) -> Result<(), String> {
    let parent = path.parent().expect("an artifact path has a parent");
    fs::create_dir_all(parent)
        .map_err(|error| format!("create directory `{}`: {error}", parent.display()))
}

fn read_bounded(path: &Path, max: u64, label: &str) -> Result<Vec<u8>, String> {
    crate::languages::inputs::read_regular(path, max as usize, label, Leaf::Follow)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let root = std::env::temp_dir().join(format!(
                "click-project-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir_all(&root).unwrap();
            Self(fs::canonicalize(root).unwrap())
        }

        fn write(&self, path: &str, contents: &str) -> PathBuf {
            let path = self.0.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, contents).unwrap();
            path
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn project_with(units: &str) -> (Scratch, Result<Project, String>) {
        let scratch = Scratch::new();
        let file = scratch.write(
            "proofs/click.project.json",
            &format!("{{\"units\": {units}}}"),
        );
        let project = Project::load(&file);
        (scratch, project)
    }

    #[test]
    fn units_refuse_unsupported_descriptions() {
        for (units, expected) in [
            (
                r#"{"cpp": {"language": "c++", "sources": {"a.cpp": {}}}}"#,
                "lists its `functions`",
            ),
            (
                r#"{"c": {"language": "c", "compiler": "/usr/bin/gcc",
                    "sources": {"a.c": {"functions": ["f"]}}}}"#,
                "`functions` requires `projection: dependency-closure`",
            ),
            (
                r#"{"rs": {"language": "rust", "compiler": "/usr/bin/gcc",
                    "crate": {"name": "a", "edition": "2021", "features": [],
                        "roots": ["a::f"], "files": ["src/lib.rs"]},
                    "sources": {"src/lib.rs": {}}}}"#,
                "takes no `compiler`",
            ),
            (
                r#"{"bad name": {"language": "c", "sources": {"a.c": {}}}}"#,
                "unit name `bad name`",
            ),
            (
                r#"{"up": {"language": "c", "sources": {"../a.c": {}}}}"#,
                "must be a relative path inside the unit root",
            ),
            (
                r#"{"none": {"language": "c", "sources": {}}}"#,
                "lists no sources",
            ),
            (
                r#"{"old": {"language": "c", "compiler": "/usr/bin/gcc",
                    "environment": {"PATH": "/usr/bin"}, "sources": {"a.c": {}}}}"#,
                "which is now `env`",
            ),
            (
                r#"{"typo": {"language": "c", "source": {"a.c": {}}}}"#,
                "unknown field `source`",
            ),
            (
                r#"{"rs": {"language": "rust", "iterators": "library", "sources": {"a.rs": {}}}}"#,
                "unknown field `iterators`",
            ),
        ] {
            let (_scratch, project) = project_with(units);
            let error = project.unwrap_err();
            assert!(error.contains(expected), "{expected}: {error}");
        }
    }

    #[test]
    fn c_headers_share_the_including_source_capture() {
        let (scratch, project) = project_with(
            r#"{"up": {
            "language": "c", "compiler": "/usr/bin/gcc",
            "sources": {
                "a.c": {"projection": "dependency-closure", "functions": ["run"]},
                "all.h": {"translation_unit": "a.c"},
                "one.h": {"translation_unit": "a.c", "functions": ["helper"]},
                "b.c": {}
            }
        }}"#,
        );
        let project = project.unwrap();
        let unit = project.c_unit("up").unwrap();
        assert_eq!(unit.sources.len(), 2);
        assert_eq!(
            unit.sources[0].functions,
            ["run", "all.h:*", "one.h:helper"]
        );
        assert!(unit.sources[1].functions.is_empty());
        let header = scratch.write("proofs/one.h", "");
        let primary = scratch.write("proofs/a.c", "");
        assert_eq!(project.unit_source(&header).unwrap().1, "a.c");
        let both = [
            ("one.h".into(), Some(header)),
            ("a.c".into(), Some(primary)),
        ];
        assert!(
            project
                .prepared_sources(&both)
                .unwrap_err()
                .contains("only once")
        );
    }

    #[test]
    fn found_from_a_nested_directory_and_selects_unit_sources() {
        let scratch = Scratch::new();
        let source = scratch.write("upstream/src/lib/add.c", "int add(int a, int b);\n");
        let other = scratch.write("proofs/local.c", "int local(void);\n");
        scratch.write(
            "proofs/click.project.json",
            r#"{"units": {"up": {"language": "c", "root": "../upstream",
                "compiler": "/usr/bin/gcc", "sources": {"src/lib/add.c": {}}}}}"#,
        );
        fs::create_dir_all(scratch.0.join("proofs/checks/deep")).unwrap();
        let project = Project::find(&scratch.0.join("proofs/checks/deep"))
            .unwrap()
            .expect("the ancestor project file");
        assert_eq!(project.root(), scratch.0.join("proofs"));
        let listed = [("add.c".to_string(), Some(source))];
        assert!(project.lists_any(&listed));
        assert!(!project.lists_any(&[("local.c".to_string(), Some(other.clone()))]));
        let error = project.prepared_sources(&listed).unwrap_err();
        assert!(error.contains("has no lock; run `click capture"), "{error}");
        let mixed = [listed[0].clone(), ("local.c".to_string(), Some(other))];
        let error = project.prepared_sources(&mixed).unwrap_err();
        assert!(
            error.contains("`verifying \"local.c\"` names no source"),
            "{error}"
        );
    }

    /// Every committed project lock is in the shared envelope and names its
    /// project's files by a root's label, not by the checkout that prepared
    /// it. The cross-host fixture keeps a lock in the earlier absolute form
    /// on purpose: it shows such a lock still loads after relocation.
    #[test]
    fn committed_project_locks_name_no_checkout_path() {
        fn visit(directory: &Path, found: &mut Vec<PathBuf>) {
            for entry in fs::read_dir(directory).unwrap() {
                let entry = entry.unwrap();
                let path = entry.path();
                if entry.file_type().unwrap().is_dir() {
                    visit(&path, found);
                } else if entry.path().ends_with(LOCK_NAME) {
                    found.push(path);
                }
            }
        }
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut locks = Vec::new();
        for directory in ["design", "examples", "integrations", "mdtests", "tests"] {
            visit(&root.join(directory), &mut locks);
        }
        assert!(locks.len() > 50, "found only {} project locks", locks.len());
        for lock in locks {
            let text = fs::read_to_string(&lock).unwrap();
            let parsed: serde_json::Value = serde_json::from_str(&text).unwrap();
            for (name, unit) in parsed["units"].as_object().unwrap() {
                assert_eq!(
                    unit["lock"]["envelope"],
                    1,
                    "unit `{name}` of `{}` is in an earlier format; run `click capture` there",
                    lock.display()
                );
            }
            if lock.ends_with("tests/fixtures/cross-host-c-import/.click/captures/manifest.json") {
                continue;
            }
            assert!(
                !text.contains("\"/home/")
                    && !text.contains("\"/tmp/")
                    && !text.contains("\"/Users/"),
                "`{}` names a checkout path; run `click capture` there",
                lock.display()
            );
        }
    }

    #[test]
    fn unit_digest_covers_the_description_and_target() {
        let (_scratch, project) = project_with(
            r#"{"up": {"language": "c", "compiler": "/usr/bin/gcc", "sources": {"a.c": {}}}}"#,
        );
        let project = project.unwrap();
        let digest = project.unit_digest("up").unwrap();
        let mut retargeted = project.clone();
        retargeted.target = CTarget::X86_64LinuxKernel;
        assert_ne!(retargeted.unit_digest("up").unwrap(), digest);
        assert_eq!(project.unit_digest("up").unwrap(), digest);
    }

    #[test]
    fn non_c_unit_digests_ignore_the_c_mode() {
        let (_scratch, project) =
            project_with(r#"{"rs": {"language": "rust", "sources": {"main.rs": {}}}}"#);
        let project = project.unwrap();
        let digest = project.unit_digest("rs").unwrap();
        let mut kernel = project.clone();
        kernel.target = CTarget::X86_64LinuxKernel;
        assert_eq!(kernel.unit_digest("rs").unwrap(), digest);
    }
}
