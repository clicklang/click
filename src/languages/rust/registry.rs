//! Cargo resolves a locked workspace and registry graph at capture and builds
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    workspace: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    member_files: BTreeSet<String>,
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
    // Package map keys are the caller's names. Preserve the compiler's
    // crate name separately when a dependency has been renamed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    library: Option<String>,
    name: String,
    version: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    checksum: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    member: Option<String>,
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
        let manifest = self.workspace.as_ref().unwrap_or(&self.manifest);
        if !files.contains_key(manifest) {
            return Err("missing locked Cargo.toml".into());
        }
        let lock = lock_path(manifest);
        let pinned = parse_lock(files.get(&lock).ok_or("missing locked Cargo.lock")?)?;
        for p in self.packages.values() {
            match (&p.member, &p.checksum) {
                (None, Some(hash)) if pinned.checksum(&p.name, &p.version)? == hash => {}
                (Some(path), None)
                    if self.member_files.contains(path)
                        && files.contains_key(path)
                        && pinned.package.iter().any(|item| {
                            item.source.is_none()
                                && item.name == p.name
                                && item.version == p.version
                        }) => {}
                _ => {
                    return Err(format!(
                        "Cargo.lock checksum or member changed for {}",
                        p.name
                    ));
                }
            }
        }
        if !files.contains_key(&self.manifest) {
            return Err("missing locked Cargo.toml".into());
        }
        let mut tracked = BTreeSet::from([self.manifest.clone(), lock]);
        tracked.extend(self.workspace.clone());
        tracked.extend(self.member_files.iter().cloned());
        tracked.extend(self.script.clone());
        Ok(tracked)
    }
    // Cargo auto-discovers build.rs even if Cargo.toml did not change.
    pub(super) fn check_script(&self, root: &Path, files: &SourceFiles) -> Result<(), String> {
        for path in std::iter::once(&self.manifest)
            .chain(self.packages.values().filter_map(|p| p.member.as_ref()))
        {
            let manifest = files.get(path).ok_or("missing Cargo.toml")?;
            let script = Path::new(path).with_file_name("build.rs");
            if files.contains_key(script.to_str().ok_or("invalid build script path")?)
                || !root.join(&script).try_exists().map_err(|e| e.to_string())?
            {
                continue;
            }
            let doc: toml::Value =
                toml::from_str(std::str::from_utf8(manifest).map_err(|_| "invalid Cargo.toml")?)
                    .map_err(|e| e.to_string())?;
            if doc.get("package").and_then(|p| p.get("build")).is_none() {
                return Err(format!(
                    "new Cargo build script `{}` requires a new capture",
                    script.display()
                ));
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
    pub(super) fn bindings(&self) -> BTreeMap<String, String> {
        self.packages
            .iter()
            .map(|(key, p)| (key.clone(), p.library.as_ref().unwrap_or(key).clone()))
            .collect()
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
    workspace_members: BTreeSet<String>,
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
    inputs: SourceFiles,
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
    keys: &BTreeMap<String, String>,
) -> Result<Outputs, String> {
    let sysroot = runtime.run_rustc(&["--print=sysroot".into()], root, LIMITS)?;
    let sysroot = Path::new(
        std::str::from_utf8(&sysroot.stdout)
            .map_err(|_| "invalid compiler sysroot")?
            .trim(),
    );
    let mut env = cargo_environment();
    let rustc = sysroot.join("bin/rustc").display().to_string();
    env.insert("RUSTC".into(), rustc.clone());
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
    // Path prefixes bind rustc's original crate names to stable package
    // identities. The longest matching source directory must win.
    let mut prefixes = BTreeMap::new();
    for p in &meta.packages {
        if let Some(key) = keys.get(&p.id) {
            let dir = p.manifest_path.parent().ok_or("missing package root")?;
            prefixes.insert(dir, key);
            if p.source.is_none()
                && let Ok(relative) = dir.strip_prefix(&meta.workspace_root)
            {
                prefixes.insert(relative, key);
            }
        }
    }
    for (dir, key) in prefixes {
        flags.push(format!(
            "--remap-path-prefix={}=/click-registry/{key}",
            dir.display()
        ));
    }
    env.insert("CARGO_ENCODED_RUSTFLAGS".into(), flags.join("\x1f"));
    let package = &meta
        .packages
        .iter()
        .find(|p| p.id == root_id)
        .ok_or("missing root package")?
        .name;
    let args = unit.arguments(&[
        "build",
        "--lib",
        "--package",
        package,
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
                // Cargo may put only a metadata stub in the rlib. Charon and
                // dep-info need the target metadata, while a host proc macro
                // must still be loaded from its dynamic library.
                let artifact = if proc_macro {
                    filenames.iter().find(|path| {
                        matches!(
                            path.extension().and_then(|ext| ext.to_str()),
                            Some("so" | "dylib")
                        )
                    })
                } else {
                    ["rmeta", "rlib"].into_iter().find_map(|ext| {
                        filenames.iter().find(|path| {
                            path.starts_with(temp.join(TARGET))
                                && path.extension().is_some_and(|actual| actual == ext)
                        })
                    })
                };
                if let Some(path) = artifact {
                    result.libraries.insert(package_id, path.clone());
                }
            }
            Message::Other => {}
        }
    }
    check_configured_cfgs(runtime, root, unit, package, &rustc, &result)?;
    Ok(result)
}

/// Cargo's configuration can set `--cfg` for every crate it builds. Click
/// compiles with its own flags, so a setting it did not use would select
/// source `cargo build` does not compile. Ask Cargo which settings are in
/// effect, from the selected package's directory; it builds nothing.
fn check_configured_cfgs(
    runtime: &Runtime,
    root: &Path,
    unit: &CargoUnit,
    package: &str,
    rustc: &str,
    outputs: &Outputs,
) -> Result<(), String> {
    let settings = |stdout: Vec<u8>| -> Result<BTreeSet<String>, String> {
        let text = String::from_utf8(stdout).map_err(|_| "invalid compiler cfg output")?;
        Ok(text.lines().map(str::to_owned).collect())
    };
    let name = |cfg: &str| cfg.split('=').next().unwrap_or_default().to_owned();
    let mut args: Vec<_> = super::profile::get()
        .flags
        .iter()
        .filter(|flag| !flag.starts_with("--edition="))
        .cloned()
        .collect();
    args.push("--print=cfg".into());
    // rustc sets these itself and rejects a `--cfg` that names one.
    let builtin: BTreeSet<_> = settings(runtime.run_rustc(&args, root, LIMITS)?.stdout)?
        .iter()
        .map(|cfg| name(cfg))
        .collect();
    let mut env = cargo_environment();
    env.insert("RUSTC".into(), rustc.into());
    // Printing the settings is an unstable Cargo option.
    env.insert("RUSTC_BOOTSTRAP".into(), "1".into());
    let manifest = root.join(&unit.path);
    let args = [
        "-Zunstable-options",
        "rustc",
        "--print=cfg",
        "--lib",
        "--package",
        package,
        "--locked",
        "--offline",
        "--manifest-path",
        manifest.to_str().ok_or("invalid Cargo manifest path")?,
        "--target",
        TARGET,
    ]
    .map(str::to_owned);
    let directory = manifest.parent().ok_or("missing package root")?;
    let configured = run_compiler(Path::new("cargo"), &args, directory, &env, LIMITS)
        .map_err(|e| format!("Cargo could not report its configured rustflags: {e}"))?;
    let mut compiled: BTreeSet<_> = outputs.cfgs.iter().cloned().collect();
    for feature in outputs.root_features.iter().flatten() {
        compiled.insert(format!("feature=\"{feature}\""));
    }
    let missing: Vec<_> = settings(configured.stdout)?
        .into_iter()
        .filter(|cfg| !builtin.contains(&name(cfg)) && !compiled.contains(cfg))
        .map(|cfg| format!("`--cfg {cfg}`"))
        .collect();
    if missing.is_empty() {
        return Ok(());
    }
    Err(format!(
        "Cargo's configured rustflags set {}, which Click does not compile with, so the proof \
         could cover code `cargo build` leaves out; set it from the package's build script with \
         `cargo::rustc-cfg`, or remove it",
        missing.join(", ")
    ))
}

fn relative_input(root: &Path, path: &Path) -> Result<String, String> {
    let name = path
        .strip_prefix(root)
        .map_err(|_| "Cargo workspace must be inside the Rust unit root")?
        .to_str()
        .ok_or("invalid Cargo input path")?;
    crate_inputs::file(root, name)?;
    Ok(name.to_owned())
}

// The .d next to each artifact records exactly the files rustc read for
// this member, including modules and include! inputs.
fn member_sources(
    root: &Path,
    workspace: &Path,
    artifact: &Path,
) -> Result<BTreeSet<String>, String> {
    let stem = artifact
        .file_stem()
        .and_then(|s| s.to_str())
        .and_then(|s| s.strip_prefix("lib"))
        .ok_or("invalid Cargo artifact name")?;
    let dep = artifact.with_file_name(format!("{stem}.d"));
    let bytes = read_regular(&dep, 1 << 20, "Cargo member dependency file", Leaf::Refuse)?;
    crate_inputs::dep_files(&bytes, workspace)?
        .into_iter()
        .map(|name| relative_input(root, &workspace.join(name)))
        .collect()
}

// Cargo IDs may contain absolute checkout paths. Never write them to a
// capture. Direct edges use the spelling rustc accepts in the caller.
// Transitive libraries without a unique name get a versioned identity.
fn package_keys(
    nodes: &[&Node],
    names: &BTreeMap<String, (&MetadataPackage, &Target)>,
    root_id: &str,
) -> Result<BTreeMap<String, String>, String> {
    let mut keys = BTreeMap::new();
    let root = nodes.last().ok_or("missing Cargo root")?;
    let root_name = &names[root_id].1.name;
    let mut taken = BTreeSet::from([root_name.clone()]);
    for edge in root.normal() {
        if matches!(edge.name.as_str(), "std" | "alloc" | "core" | "_")
            || !taken.insert(edge.name.clone())
            || keys.insert(edge.pkg.clone(), edge.name.clone()).is_some()
        {
            return Err(format!(
                "ambiguous or reserved dependency name `{}`",
                edge.name
            ));
        }
    }
    for (id, (p, lib)) in names {
        if id == root_id {
            continue;
        }
        if &lib.name == root_name {
            return Err(format!(
                "dependency crate name `{root_name}` conflicts with the selected library"
            ));
        }
        if keys.contains_key(id) {
            continue;
        }
        let key = if taken.contains(&lib.name)
            || names.values().filter(|(_, t)| t.name == lib.name).count() > 1
        {
            format!("{}@{}-{}", lib.name, p.name, p.version)
        } else {
            lib.name.clone()
        };
        if !taken.insert(key.clone()) {
            return Err(format!("ambiguous Cargo package `{key}`"));
        }
        keys.insert(id.clone(), key);
    }
    Ok(keys)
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
    let meta = metadata(&root, unit)?;
    let workspace_path = relative_input(&root, &meta.workspace_root.join("Cargo.toml"))?;
    let lock = lock_path(&workspace_path);
    let workspace = (workspace_path != manifest).then_some(workspace_path);
    let bytes = input(&root, &lock).map_err(|e| {
        format!("Cargo manifest units require Cargo.lock; run cargo generate-lockfile: {e}")
    })?;
    let pinned = parse_lock(&bytes)?;
    let mut inputs =
        SourceFiles::from([(manifest.to_owned(), manifest_bytes), (lock.clone(), bytes)]);
    if let Some(path) = &workspace {
        inputs.insert(path.clone(), input(&root, path)?);
    }
    let mut member_files = BTreeSet::new();
    let root_id = meta
        .resolve
        .root
        .as_deref()
        .ok_or("Cargo manifest needs a root package")?;
    let mut nodes = Vec::new();
    order(&meta.resolve, root_id, &mut BTreeSet::new(), &mut nodes)?;
    let mut packages = BTreeMap::new();
    let mut names = BTreeMap::new();
    for n in &nodes {
        let p = meta
            .packages
            .iter()
            .find(|p| p.id == n.id)
            .ok_or("missing Cargo package")?;
        let lib = p.library()?;
        if matches!(lib.name.as_str(), "std" | "alloc" | "core" | "_") {
            return Err(format!("reserved Cargo library name `{}`", lib.name));
        }
        if n.id != root_id && p.source.as_deref() != Some(REGISTRY) {
            if p.source.is_some() || !meta.workspace_members.contains(&p.id) {
                return Err(
                    "manifest units support crates.io and local workspace members only".into(),
                );
            }
            let path = relative_input(&root, &p.manifest_path)?;
            inputs.insert(path.clone(), input(&root, &path)?);
            member_files.insert(path);
            for target in &p.targets {
                if target.kind.iter().any(|k| k == "custom-build") {
                    let path = relative_input(&root, &target.src_path)?;
                    inputs.insert(path.clone(), input(&root, &path)?);
                    member_files.insert(path);
                }
            }
        }
        names.insert(n.id.clone(), (p, lib));
    }
    runtime.check(&root, LIMITS)?;
    let keys = package_keys(&nodes, &names, root_id)?;
    let outputs = compile(runtime, &root, unit, temp.path(), &meta, root_id, &keys)?;
    // Newer Cargo versions place each dependency in its own directory.
    // Use the reported paths for transitive crates and proc macros too.
    let mut flags: Vec<_> = outputs
        .libraries
        .values()
        .filter_map(|path| path.parent())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|dir| format!("-Ldependency={}", dir.display()))
        .collect();
    for n in nodes {
        let (p, lib) = names[&n.id];
        let mut dependencies = Vec::new();
        for edge in n.normal() {
            let dep = &keys[&edge.pkg];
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
            files.extend(workspace.clone());
            files.extend(member_files.iter().cloned());
            let config = CrateConfig {
                name: lib.name.clone(),
                edition: p.edition.clone(),
                features,
                roots: unit.roots.clone(),
                files: files.into_iter().collect(),
                registry: Some(Resolution {
                    manifest: manifest.into(),
                    workspace,
                    member_files,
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
                    inputs,
                },
            ));
        }
        let (checksum, member, src) = if p.source.is_none() {
            let path = relative_input(&root, &p.manifest_path)?;
            let artifact = outputs
                .libraries
                .get(&n.id)
                .ok_or_else(|| format!("missing workspace library {}", lib.name))?;
            member_files.extend(member_sources(&root, &meta.workspace_root, artifact)?);
            (None, Some(path), lib.src_path.clone())
        } else {
            let checksum = pinned.checksum(&p.name, &p.version)?;
            let dir = unpack(p, checksum, temp.path())?;
            let src = lib
                .src_path
                .strip_prefix(p.manifest_path.parent().unwrap())
                .map_err(|_| "Cargo library outside its package")?;
            (Some(checksum.to_owned()), None, dir.join(src))
        };
        let key = &keys[&n.id];
        packages.insert(
            key.clone(),
            Package {
                library: (*key != lib.name).then(|| lib.name.clone()),
                name: p.name.clone(),
                version: p.version.clone(),
                checksum,
                member,
                features: n.features.clone(),
                dependencies,
                exports: exports(key, &src),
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
    pub fn check(&self, files: &SourceFiles) -> Result<(), String> {
        if self
            .inputs
            .iter()
            .any(|(name, bytes)| files.get(name) != Some(bytes))
        {
            return Err("Cargo inputs changed during resolution".into());
        }
        Ok(())
    }
}
