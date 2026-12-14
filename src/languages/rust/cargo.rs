//! Direct path dependencies from explicitly locked Cargo manifests.
//! Read only the immutable unit snapshot, both during capture and on replay.
use super::crate_inputs::{CrateConfig, SourceFiles};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

#[derive(Deserialize)]
struct Package {
    name: String,
    edition: String,
    build: Option<toml::Value>,
}

#[derive(Deserialize, Default)]
struct Library {
    name: Option<String>,
    path: Option<String>,
    #[serde(default, rename = "proc-macro")]
    proc_macro: bool,
    #[serde(rename = "crate-type")]
    crate_type: Option<Vec<String>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Dependency {
    path: String,
}

#[derive(Deserialize)]
struct Manifest {
    package: Package,
    #[serde(default)]
    lib: Library,
    #[serde(default)]
    dependencies: BTreeMap<String, Dependency>,
    #[serde(default)]
    features: BTreeMap<String, Vec<String>>,
    #[serde(default, alias = "build-dependencies")]
    build_dependencies: BTreeMap<String, toml::Value>,
    #[serde(default)]
    target: BTreeMap<String, toml::Value>,
}

pub(super) struct LibraryInput {
    pub name: String,
    pub source: String,
    pub edition: String,
}

#[derive(Default)]
pub(super) struct Plan {
    pub manifests: BTreeSet<String>,
    pub libraries: Vec<LibraryInput>,
    pub registry: BTreeSet<String>,
    pub bindings: BTreeMap<String, String>,
    pub exports: BTreeMap<String, String>,
}

impl Plan {
    pub fn has_library(&self, name: &str) -> bool {
        self.registry.contains(name) || self.libraries.iter().any(|lib| lib.name == name)
    }
}

fn relative(base: &Path, path: &str) -> Result<PathBuf, String> {
    let mut result = base.to_owned();
    for part in Path::new(path).components() {
        match part {
            Component::Normal(name) => result.push(name),
            Component::CurDir => {}
            Component::ParentDir if result.pop() => {}
            _ => {
                return Err(format!(
                    "Cargo path `{path}` must stay inside the Rust unit"
                ));
            }
        }
    }
    Ok(result)
}

fn read(
    files: &SourceFiles,
    manifest: &Path,
) -> Result<(LibraryInput, BTreeMap<String, Dependency>), String> {
    let path = manifest.to_str().ok_or("Cargo path must be UTF-8")?;
    let bytes = files
        .get(path)
        .ok_or_else(|| format!("add `{path}` to crate.files"))?;
    let m: Manifest =
        toml::from_str(std::str::from_utf8(bytes).map_err(|_| "Cargo manifest must be UTF-8")?)
            .map_err(|e| {
                format!("unsupported Cargo manifest `{path}` (only direct path dependencies): {e}")
            })?;
    let name = m
        .lib
        .name
        .unwrap_or_else(|| m.package.name.replace('-', "_"));
    if name.is_empty()
        || !name
            .bytes()
            .enumerate()
            .all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit()))
        || matches!(
            name.as_str(),
            "core" | "alloc" | "std" | "_" | "self" | "super" | "crate"
        )
        || !matches!(m.package.edition.as_str(), "2021" | "2024")
        || !matches!(m.package.build, None | Some(toml::Value::Boolean(false)))
        || m.lib.proc_macro
        || m.lib.crate_type.is_some_and(|types| {
            types
                .iter()
                .any(|ty| !matches!(ty.as_str(), "lib" | "rlib"))
        })
        || !m.target.is_empty()
        || !m.build_dependencies.is_empty()
        || !m.features.is_empty()
    {
        return Err(format!(
            "unsupported Cargo library `{path}`: expected a plain 2021 or 2024 library without build scripts, features or target dependencies"
        ));
    }
    let root = manifest.parent().unwrap();
    let source = relative(root, m.lib.path.as_deref().unwrap_or("src/lib.rs"))?;
    let source = source
        .to_str()
        .ok_or("Cargo source must be UTF-8")?
        .to_owned();
    if !files.contains_key(&source) {
        return Err(format!("add `{source}` to crate.files"));
    }
    Ok((
        LibraryInput {
            name,
            source,
            edition: m.package.edition,
        },
        m.dependencies,
    ))
}

pub(super) fn plan(
    config: &CrateConfig,
    source: &str,
    files: &SourceFiles,
) -> Result<Plan, String> {
    let mut plan = Plan::default();
    if let Some(resolution) = &config.registry {
        plan.manifests = resolution.inputs(files)?;
        plan.bindings = resolution.bindings();
        plan.registry = plan.bindings.values().cloned().collect();
        plan.exports = resolution.exports();
        return Ok(plan);
    }
    let Some(manifest) = Path::new(source)
        .ancestors()
        .skip(1)
        .map(|p| p.join("Cargo.toml"))
        .find(|p| files.contains_key(p.to_str().unwrap()))
    else {
        return Ok(plan);
    };
    let (caller, dependencies) = read(files, &manifest)?;
    if caller.name != config.name
        || caller.edition != config.edition
        || caller.source != source
        || !config.features.is_empty()
    {
        return Err("Cargo library name, edition, root and features must agree with the Click crate configuration".into());
    }
    plan.manifests.insert(manifest.to_str().unwrap().into());
    let mut names = BTreeSet::from([caller.name]);
    for (key, dep) in dependencies {
        let path = relative(manifest.parent().unwrap(), &dep.path)?.join("Cargo.toml");
        let (lib, nested) = read(files, &path)?;
        if !nested.is_empty() {
            return Err(format!(
                "transitive Cargo dependencies of `{key}` are unsupported"
            ));
        }
        if key.replace('-', "_") != lib.name || !names.insert(lib.name.clone()) {
            return Err(format!(
                "Cargo path dependency `{key}` must have a unique matching library name"
            ));
        }
        plan.manifests.insert(path.to_str().unwrap().into());
        plan.libraries.push(lib);
    }
    Ok(plan)
}
