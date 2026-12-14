//! Cargo resolves a locked registry graph at capture. Cargo also builds
//! host plugins and target libraries with the pinned compiler.
//! Replay reads only the capture and the caller's locked local inputs.
use super::{
    crate_inputs::{self, CrateConfig, SourceFiles},
    runtime::Runtime,
    schema::TARGET,
};
use crate::languages::{
    compiler_process::{CompilerLimits, run_compiler},
    inputs::{Leaf, hex_digest, read_regular},
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    time::Duration,
};

const REGISTRY: &str = "registry+https://github.com/rust-lang/crates.io-index";
const LIMITS: CompilerLimits = CompilerLimits {
    timeout: Duration::from_secs(120),
    max_stdout_bytes: 16 << 20,
    max_stderr_bytes: 64 << 10,
};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Resolution {
    manifest: String,
    packages: BTreeMap<String, Package>,
    direct: Vec<String>,
    #[serde(default, skip_serializing_if = "BuildTrust::empty")]
    pub(super) build_trust: BuildTrust,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    script: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    generated: BTreeMap<String, String>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Package {
    name: String,
    version: String,
    checksum: String,
    features: Vec<String>,
    dependencies: Vec<String>,
    exports: BTreeMap<String, String>,
}
#[derive(Deserialize)]
struct CargoLock {
    package: Vec<Locked>,
}
#[derive(Deserialize)]
struct Locked {
    name: String,
    version: String,
    source: Option<String>,
    checksum: Option<String>,
}
impl CargoLock {
    fn checksum(&self, name: &str, version: &str) -> Result<&str, String> {
        self.package
            .iter()
            .find(|p| {
                p.source.as_deref() == Some(REGISTRY) && p.name == name && p.version == version
            })
            .and_then(|p| p.checksum.as_deref())
            .ok_or_else(|| format!("missing crates.io checksum for {name} {version} in Cargo.lock"))
    }
}
fn lock_path(manifest: &str) -> String {
    Path::new(manifest)
        .with_file_name("Cargo.lock")
        .to_str()
        .unwrap()
        .into()
}
fn parse_lock(bytes: &[u8]) -> Result<CargoLock, String> {
    toml::from_str(std::str::from_utf8(bytes).map_err(|_| "Cargo.lock must be UTF-8")?)
        .map_err(|e| format!("invalid Cargo.lock: {e}"))
}
impl Resolution {
    pub(super) fn inputs(&self, files: &SourceFiles) -> Result<BTreeSet<String>, String> {
        let lock = lock_path(&self.manifest);
        let pinned = parse_lock(files.get(&lock).ok_or("missing locked Cargo.lock")?)?;
        for p in self.packages.values() {
            if pinned.checksum(&p.name, &p.version)? != p.checksum {
                return Err(format!("Cargo.lock checksum changed for {}", p.name));
            }
        }
        if !files.contains_key(&self.manifest) {
            return Err("missing locked Cargo.toml".into());
        }
        let mut tracked = BTreeSet::from([self.manifest.clone(), lock]);
        tracked.extend(self.script.clone());
        Ok(tracked)
    }
    // Cargo auto-discovers build.rs even if Cargo.toml did not change.
    pub(super) fn check_script(&self, root: &Path, files: &SourceFiles) -> Result<(), String> {
        if self.script.is_none()
            && root
                .join(&self.manifest)
                .with_file_name("build.rs")
                .try_exists()
                .map_err(|e| e.to_string())?
        {
            let manifest = files.get(&self.manifest).ok_or("missing Cargo.toml")?;
            let doc: toml::Value =
                toml::from_str(std::str::from_utf8(manifest).map_err(|_| "invalid Cargo.toml")?)
                    .map_err(|e| e.to_string())?;
            if doc
                .get("package")
                .and_then(|p| p.get("build"))
                .and_then(|b| b.as_bool())
                != Some(false)
            {
                return Err("new Cargo build.rs requires a new capture".into());
            }
        }
        Ok(())
    }
    pub(super) fn add_generated(&self, files: &mut SourceFiles) -> Result<(), String> {
        for (name, text) in &self.generated {
            let path = Path::new(name);
            if !path.starts_with(".click-out")
                || !path
                    .components()
                    .all(|c| matches!(c, std::path::Component::Normal(_)))
                || files
                    .insert(name.clone(), text.as_bytes().to_vec())
                    .is_some()
            {
                return Err("invalid generated Cargo source".into());
            }
        }
        Ok(())
    }
    pub(super) fn exports(&self) -> BTreeMap<String, String> {
        self.packages
            .values()
            .flat_map(|p| p.exports.clone())
            .collect()
    }
    pub(super) fn names(&self) -> BTreeSet<String> {
        self.packages.keys().cloned().collect()
    }
}
fn input(root: &Path, name: &str) -> Result<Vec<u8>, String> {
    read_regular(
        &crate_inputs::file(root, name)?,
        1 << 20,
        "Cargo input",
        Leaf::Refuse,
    )
}
/// Locate the library for sidecar selection without starting Cargo.
pub(crate) fn manifest_source(root: &Path, manifest: &str) -> Result<String, String> {
    let path = Path::new(manifest);
    if path.file_name() != Some("Cargo.toml".as_ref()) {
        return Err("Rust manifest must name Cargo.toml".into());
    }
    let bytes = input(root, manifest)?;
    let doc: toml::Value =
        toml::from_str(std::str::from_utf8(&bytes).map_err(|_| "Cargo.toml must be UTF-8")?)
            .map_err(|e| format!("invalid Cargo.toml: {e}"))?;
    let lib = doc
        .get("lib")
        .and_then(|l| l.get("path"))
        .and_then(|p| p.as_str())
        .unwrap_or("src/lib.rs");
    let source = path.parent().unwrap().join(lib);
    let name = source.to_str().ok_or("invalid Cargo library path")?;
    crate_inputs::file(root, name)?;
    Ok(name.into())
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<MetadataPackage>,
    resolve: Graph,
    workspace_root: PathBuf,
}
#[derive(Deserialize)]
struct MetadataPackage {
    id: String,
    name: String,
    version: String,
    source: Option<String>,
    manifest_path: PathBuf,
    edition: String,
    targets: Vec<Target>,
}
#[derive(Deserialize)]
struct Target {
    name: String,
    kind: Vec<String>,
    src_path: PathBuf,
}
#[derive(Deserialize)]
struct Graph {
    root: Option<String>,
    nodes: Vec<Node>,
}
#[derive(Deserialize)]
struct Node {
    id: String,
    features: Vec<String>,
    deps: Vec<Edge>,
}
#[derive(Deserialize)]
struct Edge {
    name: String,
    pkg: String,
    dep_kinds: Vec<Kind>,
}
#[derive(Deserialize)]
struct Kind {
    kind: Option<String>,
}

impl MetadataPackage {
    fn library(&self) -> Result<&Target, String> {
        self.targets
            .iter()
            .find(|t| {
                t.kind
                    .iter()
                    .any(|k| matches!(k.as_str(), "lib" | "rlib" | "proc-macro"))
            })
            .ok_or_else(|| format!("Cargo package `{}` requires a library target", self.name))
    }
}
fn cargo_environment() -> BTreeMap<String, String> {
    [
        "PATH",
        "HOME",
        "RUSTUP_HOME",
        "CARGO_HOME",
        "CARGO_NET_OFFLINE",
        "HTTPS_PROXY",
        "HTTP_PROXY",
        "NO_PROXY",
        "SSL_CERT_FILE",
    ]
    .into_iter()
    .filter_map(|k| std::env::var(k).ok().map(|v| (k.to_owned(), v)))
    .collect()
}
#[derive(Clone, Debug)]
pub(crate) struct CargoUnit {
    pub path: String,
    pub roots: Vec<String>,
    pub features: Vec<String>,
    pub default_features: bool,
}
impl CargoUnit {
    pub(crate) fn validate_features(features: &[String]) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        for name in features {
            if name.is_empty()
                || !name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'+' | b'.'))
                || !seen.insert(name)
            {
                return Err(format!(
                    "expected distinct Cargo feature names, got `{name}`"
                ));
            }
        }
        Ok(())
    }
    // Resolve and build with the same options. Click's unit digest binds
    // the request, while the artifact records the activated feature set.
    fn arguments(&self, base: &[&str]) -> Vec<String> {
        let mut args: Vec<_> = base.iter().map(|s| s.to_string()).collect();
        if !self.default_features {
            args.push("--no-default-features".into());
        }
        if !self.features.is_empty() {
            args.push(format!("--features={}", self.features.join(",")));
        }
        args
    }
}
fn metadata(root: &Path, unit: &CargoUnit) -> Result<Metadata, String> {
    let env = cargo_environment();
    let args = unit.arguments(&[
        "metadata",
        "--format-version",
        "1",
        "--locked",
        "--filter-platform",
        TARGET,
        "--manifest-path",
        &unit.path,
    ]);
    let out = run_compiler(Path::new("cargo"), &args, root, &env, LIMITS).map_err(|e| {
        format!("Cargo metadata failed (install Cargo and update Cargo.lock before capture): {e}")
    })?;
    serde_json::from_slice(&out.stdout).map_err(|e| format!("invalid Cargo metadata: {e}"))
}

/// Postorder over normal dependencies of the selected library only.
fn order<'a>(
    graph: &'a Graph,
    id: &str,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<&'a Node>,
) -> Result<(), String> {
    if !seen.insert(id.into()) {
        return Ok(());
    }
    if seen.len() > 128 {
        return Err("Cargo graph exceeds 128 libraries".into());
    }
    let node = graph
        .nodes
        .iter()
        .find(|n| n.id == id)
        .ok_or("missing Cargo graph node")?;
    for edge in node.normal() {
        order(graph, &edge.pkg, seen, out)?;
    }
    out.push(node);
    Ok(())
}
impl Node {
    fn normal(&self) -> impl Iterator<Item = &Edge> {
        self.deps
            .iter()
            .filter(|e| e.dep_kinds.iter().any(|k| k.kind.is_none()))
    }
}

pub(super) struct Build {
    _temp: tempfile::TempDir,
    pub flags: Vec<String>,
    pub has_out_dir: bool,
    pub manifest: Vec<u8>,
    pub lock: Vec<u8>,
}
fn unpack(p: &MetadataPackage, checksum: &str, temp: &Path) -> Result<PathBuf, String> {
    let dir = p.manifest_path.parent().ok_or("missing package root")?;
    let index = dir.parent().ok_or("missing registry index")?;
    let registry = index.ancestors().nth(2).ok_or("missing Cargo registry")?;
    let label = format!("{}-{}", p.name, p.version);
    let path = registry
        .join("cache")
        .join(index.file_name().ok_or("missing Cargo cache")?)
        .join(format!("{label}.crate"));
    let bytes = read_regular(&path, 32 << 20, "Cargo registry archive", Leaf::Refuse)?;
    if hex_digest(&bytes) != checksum {
        return Err(format!("Cargo.lock checksum mismatch for {label}"));
    }
    let mut archive = tar::Archive::new(flate2::read::GzDecoder::new(bytes.as_slice()));
    let mut remaining = 128u64 << 20;
    for entry in archive.entries().map_err(|e| e.to_string())? {
        let mut entry = entry.map_err(|e| e.to_string())?;
        remaining = remaining
            .checked_sub(entry.size())
            .ok_or("Cargo archive exceeds size limit")?;
        if !entry.header().entry_type().is_file()
            || !entry.path().map_err(|e| e.to_string())?.starts_with(&label)
            || !entry.unpack_in(temp).map_err(|e| e.to_string())?
        {
            return Err(format!("unsupported archive entry in {label}"));
        }
    }
    Ok(temp.join(label))
}

/// Recognize simple, unconditional root re-exports in the checksum-checked
/// library source. Preserve the compiler path for everything else. Never
/// match declarations by their final component alone.
fn exports(name: &str, source: &Path) -> BTreeMap<String, String> {
    use syn::{Item, UseTree, Visibility};
    fn visit(tree: &UseTree, path: &str, root: &str, out: &mut BTreeMap<String, String>) {
        match tree {
            UseTree::Path(p) => visit(&p.tree, &format!("{path}::{}", p.ident), root, out),
            UseTree::Group(g) => {
                for t in &g.items {
                    visit(t, path, root, out);
                }
            }
            UseTree::Name(n) if n.ident != "self" => {
                out.insert(
                    format!("{path}::{}", n.ident),
                    format!("{root}::{}", n.ident),
                );
            }
            _ => {}
        }
    }
    let mut out = BTreeMap::new();
    if let Ok(text) = std::fs::read_to_string(source)
        && let Ok(file) = syn::parse_file(&text)
    {
        for item in file.items {
            if let Item::Use(u) = item
                && matches!(u.vis, Visibility::Public(_))
                && u.attrs.is_empty()
                && let UseTree::Path(p) = u.tree
                && p.ident == "crate"
            {
                visit(&p.tree, name, name, &mut out);
            }
        }
    }
    out
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct BuildTrust {
    scripts: BTreeSet<String>,
    proc_macros: BTreeSet<String>,
}
impl BuildTrust {
    pub(super) fn counts(&self) -> (usize, usize) {
        (self.scripts.len(), self.proc_macros.len())
    }
    pub(super) fn empty(&self) -> bool {
        self.counts() == (0, 0)
    }
}

#[derive(Deserialize)]
#[serde(tag = "reason", rename_all = "kebab-case")]
enum Message {
    CompilerArtifact {
        package_id: String,
        target: Target,
        filenames: Vec<PathBuf>,
        features: Vec<String>,
    },
    BuildScriptExecuted {
        package_id: String,
        cfgs: Vec<String>,
        out_dir: PathBuf,
    },
    #[serde(other)]
    Other,
}

#[derive(Default)]
struct Outputs {
    root_features: Option<Vec<String>>,
    libraries: BTreeMap<String, PathBuf>,
    trust: BuildTrust,
    cfgs: Vec<String>,
    out_dir: Option<PathBuf>,
}

// Use the pinned compiler for host plugins as well as target libraries.
// Cargo's JSON stream distinguishes host proc macros from target artifacts.
fn compile(
    runtime: &Runtime,
    root: &Path,
    unit: &CargoUnit,
    temp: &Path,
    meta: &Metadata,
    root_id: &str,
) -> Result<Outputs, String> {
    let sysroot = runtime.run_rustc(&["--print=sysroot".into()], root, LIMITS)?;
    let sysroot = Path::new(
        std::str::from_utf8(&sysroot.stdout)
            .map_err(|_| "invalid compiler sysroot")?
            .trim(),
    );
    let mut env = cargo_environment();
    env.insert(
        "RUSTC".into(),
        sysroot.join("bin/rustc").display().to_string(),
    );
    for key in ["LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"] {
        if let Some(value) = runtime.environment.get(key) {
            env.insert(key.into(), value.clone());
        }
    }
    let mut flags: Vec<_> = super::profile::get()
        .flags
        .iter()
        .filter(|f| !f.starts_with("--edition=") && !f.starts_with("--target="))
        .cloned()
        .collect();
    for p in &meta.packages {
        if p.id != root_id
            && let Ok(lib) = p.library()
        {
            flags.push(format!(
                "--remap-path-prefix={}=/click-registry/{}",
                p.manifest_path
                    .parent()
                    .ok_or("missing package root")?
                    .display(),
                lib.name
            ));
        }
    }
    env.insert("CARGO_ENCODED_RUSTFLAGS".into(), flags.join("\x1f"));
    let args = unit.arguments(&[
        "build",
        "--lib",
        "--locked",
        "--offline",
        "--manifest-path",
        &unit.path,
        "--message-format=json-render-diagnostics",
        "--target",
        TARGET,
        "--target-dir",
        temp.to_str().ok_or("invalid build directory")?,
    ]);
    let output = run_compiler(Path::new("cargo"), &args, root, &env, LIMITS)
        .map_err(|e| format!("Cargo build failed: {e}"))?;
    let label = |id: &str| {
        meta.packages
            .iter()
            .find(|p| p.id == id)
            .map(|p| format!("{}@{}", p.name, p.version))
            .ok_or("unknown Cargo package")
    };
    let mut result = Outputs::default();
    for message in serde_json::Deserializer::from_slice(&output.stdout).into_iter::<Message>() {
        match message.map_err(|e| format!("invalid Cargo build message: {e}"))? {
            Message::BuildScriptExecuted {
                package_id,
                cfgs,
                out_dir,
            } => {
                result.trust.scripts.insert(label(&package_id)?);
                if package_id == root_id {
                    result.cfgs = cfgs;
                    result.out_dir = Some(out_dir);
                }
            }
            Message::CompilerArtifact {
                package_id,
                target,
                filenames,
                features,
            } => {
                if package_id == root_id
                    && target
                        .kind
                        .iter()
                        .any(|k| matches!(k.as_str(), "lib" | "rlib"))
                {
                    result.root_features = Some(features);
                }
                let proc_macro = target.kind.iter().any(|k| k == "proc-macro");
                if proc_macro {
                    result.trust.proc_macros.insert(label(&package_id)?);
                }
                for path in filenames {
                    let ext = path.extension().and_then(|e| e.to_str());
                    if (proc_macro && matches!(ext, Some("so" | "dylib")))
                        || (ext == Some("rlib") && path.starts_with(temp.join(TARGET)))
                    {
                        result.libraries.insert(package_id.clone(), path);
                    }
                }
            }
            Message::Other => {}
        }
    }
    Ok(result)
}

pub(super) fn capture(
    runtime: &Runtime,
    root: &Path,
    unit: &CargoUnit,
    source: &str,
) -> Result<(CrateConfig, Build), String> {
    let manifest = unit.path.as_str();
    let root = std::fs::canonicalize(root).map_err(|e| e.to_string())?;
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let manifest_bytes = input(&root, manifest)?;
    let lock = lock_path(manifest);
    let bytes = input(&root, &lock).map_err(|e| {
        format!("Cargo manifest units require Cargo.lock; run cargo generate-lockfile: {e}")
    })?;
    let pinned = parse_lock(&bytes)?;
    let meta = metadata(&root, unit)?;
    if meta.workspace_root != root.join(manifest).parent().unwrap() {
        return Err("Cargo workspace selection is unsupported".into());
    }
    let root_id = meta
        .resolve
        .root
        .as_deref()
        .ok_or("Cargo manifest needs a root package")?;
    let mut nodes = Vec::new();
    order(&meta.resolve, root_id, &mut BTreeSet::new(), &mut nodes)?;
    let mut packages = BTreeMap::new();
    let mut names = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for n in &nodes {
        let p = meta
            .packages
            .iter()
            .find(|p| p.id == n.id)
            .ok_or("missing Cargo package")?;
        let lib = p.library()?;
        if !seen.insert(lib.name.clone())
            || matches!(lib.name.as_str(), "std" | "alloc" | "core" | "_")
        {
            return Err(format!(
                "ambiguous or reserved Cargo library name `{}`",
                lib.name
            ));
        }
        if n.id != root_id && p.source.as_deref() != Some(REGISTRY) {
            return Err("manifest units support crates.io dependencies only; use explicit crate.files for local paths".into());
        }
        names.insert(n.id.clone(), (p, lib));
    }
    runtime.check(&root, LIMITS)?;
    let outputs = compile(runtime, &root, unit, temp.path(), &meta, root_id)?;
    for n in nodes {
        let (p, lib) = names[&n.id];
        let mut flags = vec![
            format!("-Ldependency={}/{TARGET}/debug/deps", temp.path().display()),
            format!("-Ldependency={}/debug/deps", temp.path().display()),
        ];
        let mut dependencies = Vec::new();
        for edge in n.normal() {
            let dep = &names[&edge.pkg].1.name;
            if edge.name != *dep {
                return Err("renamed Cargo dependencies are not supported".into());
            }
            if n.id == root_id {
                let path = outputs
                    .libraries
                    .get(&edge.pkg)
                    .ok_or_else(|| format!("missing Cargo artifact for {dep}"))?;
                flags.push(format!("--extern={dep}={}", path.display()));
            }
            dependencies.push(dep.clone());
        }
        dependencies.sort();
        if n.id == root_id {
            if lib.src_path != root.join(source) || p.manifest_path != root.join(manifest) {
                return Err("Cargo selected a different crate root".into());
            }
            let mut args = vec![
                format!("--crate-name={}", lib.name),
                "--crate-type=rlib".into(),
                format!("--edition={}", p.edition),
            ];
            args.extend(
                super::profile::get()
                    .flags
                    .iter()
                    .filter(|f| !f.starts_with("--edition="))
                    .cloned(),
            );
            let features = outputs
                .root_features
                .ok_or("missing Cargo library feature selection")?;
            for feature in &features {
                args.extend(["--cfg".into(), format!("feature=\"{feature}\"")]);
            }
            for cfg in &outputs.cfgs {
                flags.push(format!("--cfg={cfg}"));
            }
            args.extend(flags.iter().cloned());
            let dep = temp.path().join("inputs.d");
            args.extend([
                format!("--emit=dep-info={}", dep.display()),
                lib.src_path.to_string_lossy().into_owned(),
            ]);
            let script = p
                .targets
                .iter()
                .find(|t| t.kind.iter().any(|k| k == "custom-build"))
                .map(|t| {
                    t.src_path
                        .strip_prefix(&root)
                        .map_err(|_| "build script outside project")
                        .map(|p| p.display().to_string())
                })
                .transpose()?;
            let mut runtime = runtime.clone();
            if let Some(out) = &outputs.out_dir {
                runtime
                    .environment
                    .insert("OUT_DIR".into(), out.display().to_string());
            }
            runtime.run_rustc(&args, &root, LIMITS)?;
            let mut generated = BTreeMap::new();
            let mut files = crate_inputs::cargo_files(
                &std::fs::read(dep).map_err(|e| e.to_string())?,
                &root,
                outputs.out_dir.as_deref(),
                &mut generated,
            )?;
            files.extend(script.clone());
            files.extend([manifest.to_string(), lock]);
            let config = CrateConfig {
                name: lib.name.clone(),
                edition: p.edition.clone(),
                features,
                roots: unit.roots.clone(),
                files: files.into_iter().collect(),
                registry: Some(Resolution {
                    manifest: manifest.into(),
                    packages,
                    direct: dependencies,
                    build_trust: outputs.trust,
                    script,
                    generated,
                }),
            };
            return Ok((
                config,
                Build {
                    _temp: temp,
                    has_out_dir: outputs.out_dir.is_some(),
                    flags,
                    manifest: manifest_bytes,
                    lock: bytes,
                },
            ));
        }
        let checksum = pinned.checksum(&p.name, &p.version)?;
        let dir = unpack(p, checksum, temp.path())?;
        let src = lib
            .src_path
            .strip_prefix(p.manifest_path.parent().unwrap())
            .map_err(|_| "Cargo library outside its package")?;
        packages.insert(
            lib.name.clone(),
            Package {
                name: p.name.clone(),
                version: p.version.clone(),
                checksum: checksum.into(),
                features: n.features.clone(),
                dependencies,
                exports: exports(&lib.name, &dir.join(src)),
            },
        );
    }
    Err("missing Cargo root".into())
}

pub(super) fn locked(
    bytes: &[u8],
    manifest: &str,
    roots: &[String],
) -> Result<CrateConfig, String> {
    #[derive(Deserialize)]
    struct Header {
        crate_config: CrateConfig,
    }
    let Header { crate_config: c } =
        serde_json::from_slice(bytes).map_err(|e| format!("invalid Cargo capture: {e}"))?;
    if c.roots != roots || c.registry.as_ref().is_none_or(|r| r.manifest != manifest) {
        return Err("Cargo manifest or roots differ from the capture".into());
    }
    Ok(c)
}
impl Build {
    pub fn check(&self, r: &Resolution, files: &SourceFiles) -> Result<(), String> {
        if files.get(&r.manifest) != Some(&self.manifest)
            || files.get(&lock_path(&r.manifest)) != Some(&self.lock)
        {
            return Err("Cargo inputs changed during resolution".into());
        }
        Ok(())
    }
}
