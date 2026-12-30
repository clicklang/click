//! Native Rust ULLBC adapter for the supported subset. All bodies use the same CFG path.
//! Charon owns Rust normalization; Click owns execution and checked authority.
#[cfg(test)]
mod array_lengths_tests;
mod assignment_operators;
mod box_free;
mod box_place_drop;
mod call_borrow;
mod chunks;
mod closures;
mod constants;
mod constructors;
mod core_methods;
mod drop_types;
mod enum_values;
mod enumerate;
mod generic_drops;
#[cfg(test)]
mod option_take_tests;
mod option_try;
#[cfg(test)]
mod option_try_tests;
mod panics;
mod protocol;
mod ranges;
mod referent_match;
mod result_try;
mod shared_arrays;
#[cfg(test)]
mod slice_into_iteration_tests;
mod split_slices;
#[cfg(test)]
mod split_slices_tests;
mod str_methods;
mod temporaries;
mod value_glue;
pub(super) use temporaries::{
    children as expression_children, moved_drop_operands, scalar_expression_operands,
    statement_expressions, terminator_expressions,
};
mod borrowed_methods;
mod indexed_methods;
mod traits;
mod try_flow;
mod user_iterators;
mod value_layouts;

use self::enum_values::EnumInstances;
use super::names::RustDestructor;
use super::profile;
use super::schema::{
    self as out, Expression as E, MirCallee, MirLocalId, MirStatement as S, MirTerminator as T,
    Type,
};
use crate::languages::compiler_process::{CompilerLimits, run_compiler};
use charon_lib::ast::from_rustc::LangItem;
use charon_lib::ast::{AstVisitable, TyVisitable};
use charon_lib::{ast as a, ullbc_ast as u};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Duration;

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractionArtifact {
    extractor_revision: String,
    compiler_commit: String,
    profile: String,
    flags: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crate_config: Option<super::crate_inputs::CrateConfig>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    crate_profile: Option<String>,
    /// The layouts of the instances of generic types the crate uses. The
    /// translation keeps generic declarations, which have none.
    #[serde(
        default,
        skip_serializing_if = "value_layouts::InstanceLayouts::is_empty"
    )]
    instance_layouts: value_layouts::InstanceLayouts,
    /// The field offsets of the instances of the crate's generic structs.
    /// `None` when the crate has none, and in a capture made before Click
    /// recorded them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    instance_offsets: Option<value_layouts::InstanceOffsets>,
    pub data: charon_lib::export::CrateData,
}

// Only pass concrete local paths to Charon. Its opaque option also accepts
// patterns, which must never turn a single contract into a module exclusion.
fn opaque_paths(
    config: Option<&super::crate_inputs::CrateConfig>,
    names: &BTreeSet<String>,
) -> Vec<String> {
    names
        .iter()
        .filter(|name| {
            name.split("::").all(|part| {
                !part.is_empty()
                    && part != "_"
                    && part
                        .chars()
                        .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
            })
        })
        .filter_map(|name| match config {
            Some(c) if name.starts_with(&format!("{}::", c.name)) => Some(name.clone()),
            None if !name.contains("::") => Some(format!("click_charon_trial::{name}")),
            _ => None,
        })
        .collect()
}

pub(super) fn extract_crate(
    runtime: &super::runtime::Runtime,
    source: &Path,
    root: &Path,
    crate_config: Option<&super::crate_inputs::CrateConfig>,
    sources: Option<&super::crate_inputs::SourceFiles>,
    interfaces: &BTreeSet<String>,
    build: Option<&super::registry::Build>,
) -> Result<Vec<u8>, String> {
    let executable = &runtime.executable;

    let limits = CompilerLimits {
        timeout: Duration::from_secs(30),
        max_stdout_bytes: 64 << 10,
        max_stderr_bytes: 64 << 10,
    };
    runtime.check(root, limits)?;
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    // Compile a private immutable source copy, so even include_bytes! inputs cannot
    // change between dep-info, translation, and the final source recheck.
    let source_copy = temp.path().join("sources");
    let mut runtime = runtime.clone();
    let out_dir = build
        .filter(|b| b.has_out_dir)
        .map(|_| source_copy.join(".click-out"));
    if let Some(out) = &out_dir {
        runtime
            .environment
            .insert("OUT_DIR".into(), out.display().to_string());
    }
    let environment = &runtime.environment;
    let mut copied_source = None;
    let mut cargo = super::cargo::Plan::default();
    let mut externs = build.map_or_else(Vec::new, |build| build.flags.clone());
    if let Some(c) = crate_config {
        let files = sources.ok_or("missing crate source copy")?;
        for name in files.keys() {
            let target = source_copy.join(name);
            std::fs::create_dir_all(target.parent().unwrap()).map_err(|e| e.to_string())?;
            std::fs::write(&target, files.get(name).ok_or("missing crate source file")?)
                .map_err(|e| e.to_string())?;
        }
        let relative = source
            .strip_prefix(root)
            .map_err(|_| "crate root escapes inputs")?;
        cargo = super::cargo::plan(
            c,
            relative.to_str().ok_or("invalid Rust source path")?,
            files,
        )?;
        copied_source = Some(source_copy.join(relative));
    }
    let root = if crate_config.is_some() {
        source_copy.as_path()
    } else {
        root
    };
    let source = copied_source.as_deref().unwrap_or(source);
    let flags = crate_config.map_or_else(|| profile::get().flags.clone(), |c| c.flags());
    if let Some(c) = crate_config {
        let mut observed = cargo.manifests.clone();
        for lib in &cargo.libraries {
            // Optimized MIR extraction needs a compiled library, even for an
            // opaque callee. Build only from the private locked snapshot.
            let output = temp.path().join(format!("lib{}.rlib", lib.name));
            let dep = temp.path().join(format!("{}.d", lib.name));
            let mut args = vec![
                root.join(&lib.source).to_string_lossy().into_owned(),
                "--crate-type=rlib".into(),
                format!("--crate-name={}", lib.name),
                format!(
                    "--emit=link={},dep-info={}",
                    output.display(),
                    dep.display()
                ),
                format!("--edition={}", lib.edition),
            ];
            args.extend(
                flags
                    .iter()
                    .filter(|flag| !flag.starts_with("--edition="))
                    .cloned(),
            );
            runtime
                .run_rustc(&args, root, limits)
                .map_err(|e| format!("Cargo path dependency `{}`: {e}", lib.name))?;
            observed.extend(super::crate_inputs::dep_files(
                &std::fs::read(dep).map_err(|e| e.to_string())?,
                root,
            )?);
            externs.push(format!("--extern={}={}", lib.name, output.display()));
        }
        let dep = temp.path().join("inputs.d");
        let mut rustc_args = vec![
            source.to_string_lossy().into_owned(),
            "--crate-type=lib".into(),
            format!("--crate-name={}", c.name),
            format!("--emit=dep-info={}", dep.display()),
        ];
        rustc_args.extend(flags.iter().chain(&externs).cloned());
        runtime.run_rustc(&rustc_args, root, limits).map_err(|error| {
            format!("Rust crate input check failed; the compiler sees only configured files. Check `crate.files` for missing module/include inputs.\n{}", error.replace(&format!("{}/", root.display()), ""))
        })?;
        let mut generated = std::collections::BTreeMap::new();
        observed.extend(super::crate_inputs::cargo_files(
            &std::fs::read(&dep).map_err(|e| e.to_string())?,
            root,
            out_dir.as_deref(),
            &mut generated,
        )?);
        let files = sources.ok_or("missing crate source copy")?;
        // Diagnose missing and extra configured sources before checking generated inputs.
        super::crate_inputs::check_closure(&c.files, &observed)?;
        if files.len() != observed.len() + generated.len()
            || generated
                .iter()
                .any(|(name, text)| files.get(name).map(Vec::as_slice) != Some(text.as_bytes()))
        {
            return Err("generated input closure changed".into());
        }
    }
    // Historical metadata labels remain stable so naming cleanup does not
    // rewrite frozen artifacts. They are not the frontend's product identity.
    let artifact = temp.path().join("trial.ullbc");
    let mut args: Vec<String> = [
        "rustc",
        "--ullbc",
        "--mir",
        "optimized",
        "--precise-drops",
        "--reconstruct-fallible-operations",
        "--sysroot",
        "default",
        "--opaque",
        "core",
        "--opaque",
        "alloc",
        "--opaque",
        "std",
        "--error-on-warnings",
        "--dest-file",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    args.push(artifact.to_string_lossy().into_owned());
    for lib in &cargo.libraries {
        args.extend(["--opaque".into(), lib.name.clone()]);
    }
    for name in &cargo.registry {
        args.extend(["--opaque".into(), name.clone()]);
    }
    for name in opaque_paths(crate_config, interfaces) {
        args.extend(["--opaque".into(), name]);
    }
    if let Some(c) = crate_config {
        for root in &c.roots {
            args.extend(["--start-from".into(), root.clone()]);
        }
    }
    args.extend(
        flags
            .iter()
            .chain(&externs)
            .map(|flag| format!("--rustc-arg={flag}")),
    );
    if let Some(sysroot) = &runtime.sysroot {
        args.push(format!("--rustc-arg=--sysroot={}", sysroot.display()));
    }
    args.extend([
        "--".into(),
        source.to_string_lossy().into_owned(),
        "--crate-name".into(),
        crate_config
            .map_or("click_charon_trial", |c| c.name.as_str())
            .into(),
        "--crate-type".into(),
        "lib".into(),
    ]);
    let translate = |args: &[String]| -> Result<charon_lib::export::CrateData, String> {
        run_compiler(executable, args, temp.path(), environment, limits)?;
        let metadata = std::fs::metadata(&artifact).map_err(|e| e.to_string())?;
        if !metadata.is_file() || metadata.len() > 4 << 20 {
            return Err("Rust frontend artifact exceeds its file bound".into());
        }
        let bytes = std::fs::read(&artifact).map_err(|e| e.to_string())?;
        serde_json::from_slice(&bytes).map_err(|e| format!("Charon output: {e}"))
    };
    let mut data = translate(&args)?;
    // Only a monomorphic translation has the layouts of generic instances.
    let (instance_layouts, instance_offsets) = if value_layouts::uses_instances(&data.translated) {
        std::fs::remove_file(&artifact).map_err(|e| e.to_string())?;
        args.insert(1, "--monomorphize".into());
        let instances = translate(&args)?.translated;
        (
            value_layouts::InstanceLayouts::of(&instances),
            value_layouts::declares_generic_struct(&data.translated)
                .then(|| value_layouts::InstanceOffsets::of(&instances)),
        )
    } else {
        Default::default()
    };
    // Temporary output paths are extraction metadata, not Rust semantics.
    // Keep artifacts reproducible, including configs that share one output.
    data.translated.options.dest_file = Some("trial.ullbc".into());
    if let Some(files) = sources {
        for file in &mut data.translated.files {
            if let a::FileName::Local(path) = &mut file.name {
                let absolute = if path.is_absolute() {
                    path.clone()
                } else {
                    temp.path().join(&*path)
                };
                let Ok(relative) = absolute.strip_prefix(root) else {
                    continue;
                };
                let relative = super::crate_inputs::resolve_parents(root, relative)?;
                let name = relative.to_str().ok_or("Charon source path is not UTF-8")?;
                if !files.contains_key(name) {
                    return Err("Charon source is outside the compiler source closure".into());
                }
                *path = relative;
            }
        }
    }
    // Single-file imports also need portable metadata: rustc names this input
    // by its absolute checkout path. Only this crate's file is rewritten;
    // external library locations retain their compiler identity.
    if crate_config.is_none() {
        let name = source.file_name().ok_or("Rust source needs a filename")?;
        for file in &mut data.translated.files {
            if file.crate_name == data.translated.crate_name {
                file.name = a::FileName::Local(name.into());
            }
        }
    }
    serde_json::to_vec(&ExtractionArtifact {
        extractor_revision: profile::get().extractor_revision.clone(),
        compiler_commit: profile::get().compiler_commit.clone(),
        profile: profile::get().extraction.clone(),
        flags,
        crate_config: crate_config.cloned(),
        crate_profile: crate_config.map(|_| super::crate_inputs::PROFILE_ID.into()),
        instance_layouts,
        instance_offsets,
        data,
    })
    .map_err(|e| e.to_string())
}

fn exactly_one<T>(mut items: impl Iterator<Item = T>) -> Option<T> {
    let first = items.next()?;
    items.next().is_none().then_some(first)
}

fn unsupported(what: &str) -> String {
    format!("Rust frontend does not support {what}")
}
/// Keep the originating span on a local introduced by a body rewrite.
fn push_local(
    locals: &mut a::Locals,
    name: Option<String>,
    span: a::Span,
    ty: a::Ty,
) -> a::LocalId {
    locals.locals.push_with(|index| a::Local {
        index,
        name,
        span,
        ty,
        drop_flag_for: None,
    })
}

fn span(s: a::Span) -> out::Span {
    out::Span {
        line: s.data().beg.line as usize,
        column: s.data().beg.col as usize + 1,
    }
}
/// A macro's generated code can belong to a different file from its caller.
/// Keep the reported filename and line together, preferring either recorded
/// span in the enclosing item's file and otherwise the item's own location.
fn refusal_location(
    krate: &a::TranslatedCrate,
    source: &str,
    candidate: a::Span,
    enclosing: a::Span,
) -> String {
    let enclosing = enclosing.data();
    let selected = [Some(candidate.data()), candidate.generated_from_span()]
        .into_iter()
        .flatten()
        .find(|span| span.file_id == enclosing.file_id)
        .unwrap_or(enclosing);
    let filename = krate
        .files
        .get(selected.file_id)
        .and_then(|file| {
            if let a::FileName::Local(path) = &file.name {
                path.to_str()
            } else {
                None
            }
        })
        .unwrap_or(source);
    format!("{filename}:{}", selected.beg.line)
}
fn simple_name(n: &a::Name, krate: &str) -> Result<String, String> {
    match n.name.as_slice() {
        [a::PathElem::Ident(c, d), a::PathElem::Ident(name, nd)]
            if c == krate && d.is_zero() && nd.is_zero() =>
        {
            Ok(name.clone())
        }
        _ => Err(unsupported("nested or disambiguated source items")),
    }
}
// Length-prefixed, tagged components keep Rust paths injective in C identifiers.
fn qualified_item_name(name: &a::Name, krate: &str) -> Result<String, String> {
    let Some(a::PathElem::Ident(root, d)) = name.name.first() else {
        return Err(unsupported("qualified declaration root"));
    };
    if root != krate || !d.is_zero() {
        return Err(unsupported("qualified declaration crate identity"));
    }
    let mut segments = Vec::with_capacity(name.name.len());
    for part in &name.name {
        let a::PathElem::Ident(n, d) = part else {
            return Err(unsupported("record path component"));
        };
        if !d.is_zero() {
            return Err(unsupported("disambiguated source declaration"));
        }
        segments.push(n.as_str());
    }
    Ok(super::names::qualified_name(segments))
}
// Resolve the same locked crate identity for function and type diagnostics.
fn dependency_name(
    krate: &a::TranslatedCrate,
    item: &a::Name,
    span: a::Span,
    cargo: &super::cargo::Plan,
) -> Result<Option<String>, String> {
    let Some(a::PathElem::Ident(root, _)) = item.name.first() else {
        return Ok(None);
    };
    if !cargo.has_library(root) {
        return Ok(None);
    }
    // A registry crate may share its name with a sysroot dependency.
    // Charon then disambiguates the crate segment. Require the compiler
    // source to belong to the locked package before dropping that index.
    let key = if cargo.registry.contains(root) {
        let file = krate
            .files
            .get(span.data().file_id)
            .ok_or("missing registry declaration source")?;
        let key = match &file.name {
            a::FileName::Virtual(path) => path
                .strip_prefix("/click-registry")
                .ok()
                .and_then(|p| p.iter().next())
                .and_then(|s| s.to_str()),
            _ => None,
        }
        .filter(|key| &file.crate_name == root && cargo.bindings.get(*key) == Some(root))
        .ok_or_else(|| format!("dependency declaration outside the locked package `{root}`"))?;
        if key.contains('@') {
            return Err(format!(
                "dependency `{key}` needs a direct Cargo alias for its interface"
            ));
        }
        key
    } else {
        root.as_str()
    };
    // An inherent method cannot use a free-function interface. Report its
    // receiver and method instead of a path encoding failure.
    if let [
        ..,
        a::PathElem::Impl(a::ImplElem::Ty(binder)),
        a::PathElem::Ident(method, _),
    ] = item.name.as_slice()
        && let a::TyKind::Adt(r) = binder.skip_binder.kind()
        && let Some(decl) = krate.type_decls.get(r.id)
        && let Some(a::PathElem::Ident(receiver, _)) = decl.item_meta.name.name.last()
    {
        return Err(unsupported(&format!(
            "dependency method `{key}::{receiver}::{method}` (only free-function interfaces are supported)"
        )));
    }
    let name = if cargo.registry.contains(root) {
        let mut path = item.clone();
        path.name[0] = a::PathElem::Ident(key.to_owned(), a::Disambiguator::ZERO);
        qualified_item_name(&path, key)?
    } else {
        qualified_item_name(item, root)?
    };
    Ok(Some(name))
}

fn automatically_derived(imp: &a::TraitImpl) -> bool {
    imp.item_meta.attr_info.attributes.iter().any(|attr| {
        matches!(
            attr,
            a::Attribute::Builtin(charon_lib::ast::from_rustc::AttributeKind::AutomaticallyDerived)
        )
    })
}

// A derive can generate helper types inside its method. Follow the
// enclosing implementation even when the helper is rejected first.
fn derived_method(krate: &a::TranslatedCrate, item: &a::Name) -> Option<String> {
    item.name.windows(2).find_map(|parts| {
        let [
            a::PathElem::Impl(a::ImplElem::Trait(id)),
            a::PathElem::Ident(method, _),
        ] = parts
        else {
            return None;
        };
        let imp = krate.trait_impls.get(*id)?;
        if !automatically_derived(imp) {
            return None;
        }
        let tr = krate.trait_decls.get(imp.impl_trait.id)?;
        let a::PathElem::Ident(name, _) = tr.item_meta.name.name.last()? else {
            return None;
        };
        Some(format!("in derived `{name}::{method}`"))
    })
}

/// A dependency never contributes an executable body. Match Charon's
/// declaration identity first, then require the sidecar's explicit import.
fn dependency_function(
    krate: &a::TranslatedCrate,
    f: &a::FunDecl,
    cargo: &super::cargo::Plan,
    interfaces: &BTreeSet<String>,
) -> Result<Option<String>, String> {
    let Some(name) = dependency_name(krate, &f.item_meta.name, f.item_meta.span, cargo)? else {
        return Ok(None);
    };
    let canonical = crate::languages::rust::names::display_rust_names(&name);
    let name = match cargo.exports.get(canonical.as_ref()) {
        Some(alias) if !interfaces.contains(canonical.as_ref()) => {
            super::names::qualified_name(alias.split("::"))
        }
        _ => name,
    };
    let path = crate::languages::rust::names::display_rust_names(&name);
    if !interfaces.contains(path.as_ref()) {
        return Err(format!(
            "Cargo dependency function `{path}` requires an imported .interface.click contract"
        ));
    }
    if !matches!(f.src, a::FunSource::Normal)
        || !matches!(f.body, a::Body::Opaque)
        || f.signature.is_unsafe
        || f.signature.is_variadic
        || f.signature.abi != a::Abi::Rust
        || !f.generics.types.is_empty()
        || !f.generics.const_generics.is_empty()
    {
        return Err(unsupported(&format!(
            "dependency function `{path}`: expected a safe, non-generic free function"
        )));
    }
    Ok(Some(name))
}

/// The type argument a box's library functions are instantiated at: a crate
/// struct's name, or a scalar's Rust name, `Box::new<u32>`.
pub(super) fn boxed_type_name(pointee: &Type) -> String {
    pointee
        .resource_type_name()
        .expect("a supported box pointee")
}

fn external_declaration(
    name: String,
    return_type: Type,
    parameters: Vec<out::Place>,
    span: out::Span,
) -> out::Function {
    out::Function {
        sites: Vec::new(),
        name,
        return_type,
        parameters,
        body: vec![],
        mir: None,
        external: true,
        captures: 0,
        implements: None,
        instance_of: None,
        core_method: None,
        copy_parameters: BTreeSet::new(),
        span,
    }
}

pub(super) fn core_declaration<'a>(
    name: &str,
    result: Type,
    parameters: impl IntoIterator<Item = (&'a str, Type)>,
    specification: String,
    span: out::Span,
) -> out::Function {
    let parameters = parameters
        .into_iter()
        .map(|(name, value_type)| out::Place {
            name: name.into(),
            value_type,
            span: span.clone(),
        })
        .collect();
    out::Function {
        core_method: Some(specification),
        ..external_declaration(name.into(), result, parameters, span)
    }
}

/// Bind imported types to the corresponding interface parameter slots.
/// Names, including those for synthetic inputs at expiry, belong to the
/// library declaration and may differ between a method and its companion.
pub(super) fn generic_declaration(
    name: &str,
    result: Type,
    parameters: impl IntoIterator<Item = Type>,
    specification: String,
    span: out::Span,
) -> out::Function {
    let (generic, _) = super::names::split_type_arguments(name);
    let formals =
        super::standard_library::formal_parameters(&generic).expect("registered generic interface");
    let mut actuals = parameters.into_iter();
    let declaration = core_declaration(
        name,
        result,
        formals.iter().map(|formal| {
            (
                formal.as_str(),
                actuals.next().expect("missing library input"),
            )
        }),
        specification,
        span,
    );
    assert!(actuals.next().is_none(), "extra library input");
    declaration
}

/// An expiry takes the saved inputs and, for an element loan, the
/// returned slot. A mutable receiver can also supply its entry value.
pub(super) fn expiry_declaration(
    function: &out::Function,
    loan: &super::ReturnedLoan,
) -> out::Function {
    // The declaration has library parameter order, even for a caller that
    // binds the receiver to a different parameter or supplies a constant.
    let inputs = function
        .parameters
        .iter()
        .take(1 + loan.arguments.len())
        .filter(|_| !loan.detached())
        .map(|p| p.value_type.clone());
    let before = loan.snapshot().map(|_| {
        let Type::Reference { pointee, .. } = &function.parameters[0].value_type else {
            unreachable!("a mutable library receiver is a reference")
        };
        (**pointee).clone()
    });
    generic_declaration(
        loan.expiry.name(),
        Type::Unit,
        inputs
            .chain(loan.parent_type().cloned())
            .chain(
                loan.expiry
                    .uses_result()
                    .then(|| function.return_type.clone()),
            )
            .chain(before),
        format!("{}::on_expiry", function.core_method.as_ref().unwrap()),
        function.span.clone(),
    )
}

// All deferred instances in one body share the caller's binders.
type ParameterScope = std::rc::Rc<[Option<Type>]>;

impl Adapter<'_> {
    fn with_callable_parameters<R>(
        &self,
        types: impl Into<ParameterScope>,
        read: impl FnOnce() -> R,
    ) -> R {
        let previous = self.callable_parameters.replace(types.into());
        let spellings = self.parameter_spellings.take();
        let result = read();
        self.parameter_spellings.replace(spellings);
        self.callable_parameters.replace(previous);
        result
    }

    /// A function declared in an `extern` block: its name, its scalar
    /// parameters by position, since Charon keeps no names for a foreign
    /// item, and no body. A sidecar's `extern fn` names the parameters.
    fn external_function(&self, name: &str, f: &a::FunDecl) -> Result<out::Function, String> {
        let scalar = |ty: &Type| ty.is_scalar();
        let return_type = self.ty(&f.signature.output)?;
        let foreign = matches!(f.body, a::Body::Extern(_));
        if foreign && !scalar(&return_type) && return_type != Type::Unit {
            return Err(unsupported(
                "extern function result other than a scalar or ()",
            ));
        }
        let parameters = f
            .signature
            .inputs
            .iter()
            .enumerate()
            .map(|(index, ty)| {
                let value_type = self.ty(ty)?;
                if foreign && !scalar(&value_type) {
                    return Err(unsupported("extern function parameter other than a scalar"));
                }
                Ok(out::Place {
                    name: MirLocalId::PositionalParameter { position: index },
                    value_type,
                    span: span(f.item_meta.span),
                })
            })
            .collect::<Result<_, String>>()?;
        Ok(external_declaration(
            name.into(),
            return_type,
            parameters,
            span(f.item_meta.span),
        ))
    }

    /// The types a call gives its callee's abstract parameters. An instance
    /// needs the same source type spelling that selects its type resource.
    fn call_instantiation(
        &self,
        callee_parameters: &[Option<Type>],
        pointer: &a::FnPtr,
    ) -> Result<Option<generic_drops::Instantiation>, String> {
        if !callee_parameters
            .iter()
            .any(|parameter| matches!(parameter, Some(Type::Parameter { .. })))
        {
            return Ok(None);
        }
        if pointer.generics.types.len() != callee_parameters.len() {
            return Err(unsupported("generic call of a different arity"));
        }
        let mut checked = BTreeSet::new();
        let types = callee_parameters
            .iter()
            .zip(pointer.generics.types.iter())
            .enumerate()
            .map(|(slot, (parameter, argument))| match parameter {
                Some(Type::Parameter { .. }) => {
                    if self.drop_runs_crate_code(argument) {
                        checked.insert(slot);
                    }
                    let ty = self.ty(argument)?;
                    if ty.resource_type_name().is_none() {
                        return Err(unsupported(
                            "generic call at a type without a resource spelling",
                        ));
                    }
                    Ok(Some(ty))
                }
                other => Ok(other.clone()),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Some(generic_drops::Instantiation { types, checked }))
    }

    /// A generic callee's parameter and result types with its type
    /// parameters at `types`.
    fn signature_types_at(
        &self,
        callee: &a::FunDecl,
        types: &[Option<Type>],
    ) -> Result<(Vec<Type>, Type), String> {
        self.with_callable_parameters(types, || {
            let inputs = self.parameter_types(callee.signature.inputs.iter())?;
            Ok((inputs, self.ty(&callee.signature.output)?))
        })
    }

    /// The name of generic function `id`'s instance at `types`, recorded so
    /// the import declares it: a trait implementation's method is named for
    /// the instance of its trait, `<Echo as Keep<i32>>::keep`; another
    /// function, by its path then each type argument.
    pub(super) fn generic_instance(
        &self,
        id: a::FunDeclId,
        callee: &a::FunDecl,
        types: &[Option<Type>],
    ) -> Result<String, String> {
        // The instance at the callee's own type parameters, a call from
        // generic code whose parameters share their names, is the generic
        // function itself.
        if callee.generics.types.len() == types.len()
            && callee
                .generics
                .types
                .iter()
                .zip(types)
                .all(|(parameter, ty)| match ty {
                    Some(Type::Parameter { name }) => *name == parameter.name,
                    _ => ty.is_none(),
                })
            && let Some(name) = self.functions.get(&id)
        {
            return Ok(name.clone());
        }
        let name = match &callee.src {
            a::FunSource::TraitImpl {
                trait_ref,
                impl_ref,
                item_id,
                ..
            } if self.interface_trait(trait_ref.id)? => {
                let imp = self
                    .krate
                    .trait_impls
                    .get(impl_ref.id)
                    .ok_or_else(|| unsupported("missing trait implementation"))?;
                let (name, _) = self.with_callable_parameters(types, || {
                    self.trait_impl_method_names(callee, imp, trait_ref.id, *item_id)
                })?;
                name
            }
            // A generic struct's method is named at the instance's `impl`
            // type, `<impl Cell<i32>>::get`.
            _ if callee.item_meta.name.name.iter().any(|part| {
                matches!(part, a::PathElem::Impl(a::ImplElem::Ty(binder)) if !binder.params.is_empty())
            }) =>
            {
                if !self.functions.contains_key(&id) {
                    return Err(self.unmodeled_call(callee));
                }
                self.qualified_function_name_at(&callee.item_meta.name, Some(types))?
            }
            _ => {
                let mut name = self
                    .functions
                    .get(&id)
                    .ok_or_else(|| self.unmodeled_call(callee))?
                    .clone();
                push_type_arguments(&mut name, types.iter());
                name
            }
        };
        self.generic_instances.borrow_mut().insert(
            GenericInstanceTarget::Named(name.clone()),
            (id, types.to_vec()),
        );
        Ok(name)
    }

    /// Declare one instance of an ownership operation supplied by the
    /// library. Its contract is specialized by the ordinary generic pass.
    pub(super) fn owner_library_function(&self, method: &str, argument: &Type) -> String {
        let function = super::standard_library::owner_function(method, &boxed_type_name(argument));
        self.core_methods
            .borrow_mut()
            .entry(function.clone())
            .or_insert_with(|| {
                let (parameter, input, result) =
                    super::standard_library::owner_signature(method, argument);
                core_declaration(
                    &function,
                    result,
                    [(parameter, input)],
                    method.into(),
                    out::Span { line: 0, column: 0 },
                )
            });
        function
    }

    fn qualified_function_name(&self, name: &a::Name) -> Result<String, String> {
        self.qualified_function_name_at(name, None)
    }

    /// The importer name of the function at `name`, with the `impl` type of
    /// a generic struct's method at `arguments`, `<impl Cell<i32>>::get`, or
    /// at its own parameters when there are none, `<impl Cell<T>>::get`. The
    /// arguments after the block's are the method's own, which end the name:
    /// `<impl Cell<i32>>::put<u8>` is not `<impl Cell<i32>>::put<u64>`.
    fn qualified_function_name_at(
        &self,
        name: &a::Name,
        arguments: Option<&[Option<Type>]>,
    ) -> Result<String, String> {
        let Some(a::PathElem::Ident(root, d)) = name.name.first() else {
            return Err(unsupported("qualified function root"));
        };
        if root != &self.krate.crate_name || !d.is_zero() {
            return Err(unsupported("qualified function crate identity"));
        }
        let mut encoded = super::names::qualified_name([]);
        let mut block_parameters = 0;
        for part in &name.name {
            match part {
                a::PathElem::Ident(n, d) if d.is_zero() => {
                    super::names::push_path_segment(&mut encoded, n)
                }
                a::PathElem::Impl(a::ImplElem::Ty(binder)) if binder.params.is_empty() => {
                    let id = self.record_id(&binder.skip_binder)?;
                    super::names::push_impl_type(&mut encoded, &self.records[&id]);
                }
                // A generic struct's own `impl<T> Cell<T>`: the type is the
                // instance at the block's parameters, or at `arguments`.
                a::PathElem::Impl(a::ImplElem::Ty(binder))
                    if binder.params.const_generics.is_empty()
                        && let a::TyKind::Adt(r) = binder.skip_binder.kind()
                        && let Some(base) = self.generic_records.get(&r.id) =>
                {
                    let mut record = base.clone();
                    for argument in r.generics.types.iter() {
                        let a::TyKind::TypeVar(a::DeBruijnVar::Bound(_, var)) = argument.kind()
                        else {
                            return Err(unsupported("generic struct `impl` at other types"));
                        };
                        let spelling = match arguments {
                            None => binder
                                .params
                                .types
                                .get(*var)
                                .map(|parameter| parameter.name.clone()),
                            Some(arguments) => arguments
                                .get(var.index())
                                .cloned()
                                .flatten()
                                .as_ref()
                                .and_then(Type::resource_type_name),
                        }
                        .ok_or_else(|| unsupported("generic struct `impl` at other types"))?;
                        super::names::push_type_argument(&mut record, &spelling);
                    }
                    super::names::push_impl_type(&mut encoded, &record);
                    block_parameters = binder.params.types.iter().count();
                }
                _ => return Err(unsupported("qualified function path component")),
            }
        }
        push_type_arguments(
            &mut encoded,
            arguments.unwrap_or_default().iter().skip(block_parameters),
        );
        Ok(encoded)
    }
}

/// Ends an instance's name with its type arguments. A callable parameter,
/// `F: Fn(i32) -> i32`, is not one: it has no type resource, and a call of
/// the instance passes the function itself.
fn push_type_arguments<'a>(name: &mut String, types: impl Iterator<Item = &'a Option<Type>>) {
    for spelling in types.flatten().filter_map(Type::resource_type_name) {
        super::names::push_type_argument(name, &spelling);
    }
}

fn local_trait_method(
    f: &a::FunDecl,
    imp: &a::TraitImpl,
    trait_id: a::TraitDeclId,
    item: a::TraitMethodId,
) -> bool {
    imp.item_meta.is_local
        && !imp.is_unsafe
        && !imp.is_negative
        && matches!(imp.src, a::TraitImplSource::Normal)
        && imp.impl_trait.id == trait_id
        && imp.generics.types.is_empty()
        && imp.generics.const_generics.is_empty()
        && imp
            .methods
            .get(item)
            .is_some_and(|m| m.skip_binder.id == f.def_id)
        && f.item_meta.is_local
        && matches!(f.body, a::Body::Unstructured(_))
        && !f.signature.is_unsafe
        && !f.signature.is_variadic
        && f.signature.abi == a::Abi::Rust
        && f.generics.types.is_empty()
        && f.generics.const_generics.is_empty()
}

fn local_impl_method_path(name: &a::Name, krate: &str, id: a::TraitImplId, method: &str) -> bool {
    let n = name.name.len();
    n >= 3
        && matches!(&name.name[0], a::PathElem::Ident(root, d) if root == krate && d.is_zero())
        && name.name[..n - 2]
            .iter()
            .all(|p| matches!(p, a::PathElem::Ident(_,d) if d.is_zero()))
        && matches!(&name.name[n-2], a::PathElem::Impl(a::ImplElem::Trait(found)) if *found == id)
        && matches!(&name.name[n-1], a::PathElem::Ident(found,d) if found == method && d.is_zero())
}

/// A variant with its field types at the actual arguments of the enum.
struct EnumVariant {
    id: a::VariantId,
    name: String,
    discriminant: a::IntegerValue,
    fields: Vec<a::Ty>,
}

/// The scalar subset supported by constants, callables and trait dispatch.
fn restricted_scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::I32 | Type::U8 | Type::U16 | Type::U32 | Type::Usize | Type::Bool
    )
}

/// An instance of a generic struct: the struct, its type arguments and how
/// the recorded instances spell those.
type RecordInstance = (a::TypeDeclId, Vec<Type>, Vec<Option<String>>);

fn concrete_size(size: &a::Size) -> Result<u32, String> {
    let Some(expr) = &size.chosen else {
        return Err(unsupported("symbolic layout"));
    };
    let a::SizeExprKind::Constant(c) = expr.kind() else {
        return Err(unsupported("symbolic layout"));
    };
    let a::ConstantExprKind::Integer(a::IntegerValue::Unsigned(_, value)) = c.kind() else {
        return Err(unsupported("symbolic layout"));
    };
    u32::try_from(*value).map_err(|_| unsupported("large layout"))
}

/// Whether `ty` is `str`, the UTF-8 byte sequence a `&str` refers to.
fn str_type(ty: &a::Ty) -> bool {
    matches!(ty.kind(), a::TyKind::Adt(r) if r.builtin == Some(a::BuiltinAdt::Str))
}

fn byte_slice(ty: &a::Ty) -> bool {
    matches!(ty.kind(), a::TyKind::Slice(element, _) if matches!(element.kind(), a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(a::UIntTy::U8)))))
}

#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum GenericInstanceTarget {
    Named(String),
    Destructor(RustDestructor),
}

impl GenericInstanceTarget {
    fn contract_name(&self) -> String {
        match self {
            Self::Named(name) => name.clone(),
            Self::Destructor(target) => target.contract_name(),
        }
    }
}

struct Adapter<'a> {
    /// Only bodies with a scalar slice iterator use the dedicated
    /// SharedArrayOption representation for its next() results.
    scalar_iteration: bool,
    cargo: &'a super::cargo::Plan,
    crate_mode: bool,
    krate: &'a a::TranslatedCrate,
    records: BTreeMap<a::TypeDeclId, String>,
    /// The crate's enums and modeled core errors, by the name their `spec enum` takes.
    enums: BTreeMap<a::TypeDeclId, String>,
    functions: BTreeMap<a::FunDeclId, String>,
    destructors: BTreeMap<a::TypeDeclId, a::FunDeclId>,
    /// Which user methods are reachable through owning fields, before
    /// function names and their instances have been assigned.
    drop_types: drop_types::DropTypes,
    /// The compiler's drop glue of each crate struct holding a box, imported
    /// as a function whose sidecar contract is `impl Destruct`'s
    /// `drop_glue`.
    drop_glues: BTreeMap<a::TypeDeclId, a::FunDeclId>,
    /// Each closure's `ClosureAsFn` function, by the closure's name.
    closure_shims: BTreeMap<a::FunDeclId, String>,
    closure_declarations: std::collections::HashMap<Vec<a::PathElem>, a::Span>,
    closure_sources: std::cell::RefCell<BTreeMap<usize, super::source_statements::ClosureSites>>,
    /// The `Fn::call` methods of closures, imported as the closures, with
    /// each closure's state type.
    closure_calls: BTreeMap<a::FunDeclId, a::TypeDeclId>,
    /// The names of the crate's own `Iterator::next` functions.
    user_iterator_nexts: BTreeSet<String>,
    /// The variables each closure captures, by its state type.
    closure_captures: BTreeMap<a::TypeDeclId, Vec<closures::Capture>>,
    /// The callable type of each type parameter of the function being
    /// adapted, `F: Fn(i32) -> i32`, by its index; `None` for one that is not.
    callable_parameters: std::cell::RefCell<ParameterScope>,
    /// How the recorded instances spell those types, while the fields of a
    /// generic struct's instance are read.
    parameter_spellings: std::cell::RefCell<Vec<Option<String>>>,
    /// The type parameters of the function being imported bound by `Copy`,
    /// whose values have no drop.
    copy_parameters: std::cell::RefCell<BTreeSet<String>>,
    /// The crate trait method implementations, by the interface function
    /// each implements.
    trait_impl_methods: BTreeMap<a::FunDeclId, String>,
    /// Each crate struct a call passes as a crate trait's object, with the
    /// trait: the struct's pack and unpack functions are imported.
    /// Each generic crate trait's instances an implementation or a call
    /// names, by importer name, with their type arguments after `Self`.
    trait_instances: std::cell::RefCell<BTreeMap<a::TraitDeclId, BTreeMap<String, Vec<a::Ty>>>>,
    /// Each instance of a generic function a call names, by its name: the
    /// generic function and the type each of its type parameters takes.
    generic_instances:
        std::cell::RefCell<BTreeMap<GenericInstanceTarget, (a::FunDeclId, Vec<Option<Type>>)>>,
    /// Discharge these once all the selected generic bodies are known.
    drop_requests: std::cell::RefCell<BTreeMap<String, generic_drops::Request>>,
    /// Each crate trait instance's type arguments after `Self`, as they were
    /// when it was named.
    instance_types: std::cell::RefCell<BTreeMap<String, Vec<Type>>>,
    /// The crate's generic structs, `struct Cell<T>`, by their names.
    generic_records: BTreeMap<a::TypeDeclId, String>,
    /// Each instance of a generic struct a type names, `Cell<T>` or
    /// `Cell<i32>`, by its name.
    record_instances: std::cell::RefCell<BTreeMap<String, RecordInstance>>,
    /// Each generic enum instance, after its dependencies.
    enum_instances: std::cell::RefCell<EnumInstances>,
    /// Checked by-value glue and the instantiations actually used by owners.
    value_glue: std::cell::RefCell<BTreeMap<String, out::Function>>,
    /// The external function of each Rust core method a call names, by its
    /// name: `u32::min`, declared once per method and type.
    core_methods: std::cell::RefCell<BTreeMap<String, out::Function>>,
    /// The compiler's layouts of generic instances.
    instance_layouts: &'a value_layouts::InstanceLayouts,
    instance_offsets: Option<&'a value_layouts::InstanceOffsets>,
    /// The layout of each generic struct's instance rustc states one for, by
    /// its name.
    record_layouts: std::cell::RefCell<BTreeMap<String, value_layouts::RecordLayout>>,
    /// The layout of each datatype value adapted, by its type.
    value_layouts: std::cell::RefCell<BTreeMap<Type, (u32, u32)>>,
}

impl Adapter<'_> {
    // Preserve the string type at call boundaries and in tuple and Option fields.
    // A local string inside the body is read as a byte slice.
    fn signature_type(&self, ty: &a::Ty) -> Result<Type, String> {
        if str_methods::shared_str(ty) {
            Ok(Type::str_ref())
        } else {
            self.ty(ty)
        }
    }

    fn parameter_types<'a>(
        &self,
        inputs: impl Iterator<Item = &'a a::Ty>,
    ) -> Result<Vec<Type>, String> {
        inputs.map(|ty| self.ty(ty)).collect()
    }

    /// The compiler projects a box's address into a temporary raw pointer
    /// before dereferencing it. It has the same representation as the box.
    /// Keep this local to those operations: signatures, type arguments and
    /// fields always use `ty`, which refuses raw pointers.
    fn box_access_type(&self, ty: &a::Ty) -> Result<Type, String> {
        if let a::TyKind::RawPtr(pointee, _) = ty.kind()
            && self.boxable(pointee)
        {
            return Ok(Type::Box {
                pointee: Box::new(self.ty(pointee)?),
            });
        }
        self.ty(ty)
    }

    fn ty(&self, t: &a::Ty) -> Result<Type, String> {
        let ty = self.adapted_type(t)?;
        self.record_value_layout(t, &ty);
        Ok(ty)
    }
    fn adapted_type(&self, t: &a::Ty) -> Result<Type, String> {
        // Only diagnose types as we lower them. Opaque libraries may
        // mention many other types that the selected roots never use.
        if let a::TyKind::Adt(r) = t.kind()
            && let Some(decl) = self.krate.type_decls.get(r.id)
            && !decl.item_meta.is_local
            && let Some(name) = dependency_name(
                self.krate,
                &decl.item_meta.name,
                decl.item_meta.span,
                self.cargo,
            )?
        {
            let path = crate::languages::rust::names::display_rust_names(&name);
            return Err(unsupported(&format!(
                "dependency type `{path}` (type interfaces are not yet supported)"
            )));
        }
        Ok(match t.kind() {
            a::TyKind::Scalar(a::ScalarTy::Bool) => Type::Bool,
            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Signed(kind))) => match kind {
                a::IntTy::I8 => Type::I8,
                a::IntTy::I16 => Type::I16,
                a::IntTy::I32 => Type::I32,
                a::IntTy::I64 => Type::I64,
                a::IntTy::Isize => Type::Isize,
                _ => {
                    return Err(unsupported(&format!(
                        "integer width `{}`",
                        self.describe_type(t)
                    )));
                }
            },
            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(kind))) => match kind {
                a::UIntTy::U8 => Type::U8,
                a::UIntTy::U16 => Type::U16,
                a::UIntTy::U32 => Type::U32,
                a::UIntTy::U64 => Type::U64,
                a::UIntTy::Usize => Type::Usize,
                _ => {
                    return Err(unsupported(&format!(
                        "integer width `{}`",
                        self.describe_type(t)
                    )));
                }
            },
            a::TyKind::Ref(_, pointee, a::RefKind::Shared) if str_type(pointee) => Type::str_ref(),
            a::TyKind::Ref(_, pointee, a::RefKind::Mut) if str_type(pointee) => {
                return Err(unsupported("`&mut str`"));
            }
            a::TyKind::Ref(_, pointee, kind) if matches!(pointee.kind(), a::TyKind::Slice(..)) => {
                let a::TyKind::Slice(element, _) = pointee.kind() else {
                    unreachable!()
                };
                let element = self.ty(element)?;
                if !element.is_integer() {
                    return self.borrowed_type(
                        super::names::slice_handle(*kind == a::RefKind::Mut),
                        element,
                    );
                }
                Type::slice_ref(element, *kind == a::RefKind::Mut)
            }
            // An `F: Fn(A) -> R` parameter is a callable value, and so is a
            // shared reference to one, which a call through it borrows.
            a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == 0 => self
                .callable_parameters
                .borrow()
                .get(id.index())
                .cloned()
                .flatten()
                .ok_or_else(|| unsupported("type parameter other than an Fn or a crate trait"))?,
            // A reference to a type parameter bound by a crate trait is a
            // reference to a value of unknown type.
            a::TyKind::Ref(_, pointee, kind)
                if matches!(pointee.kind(), a::TyKind::TypeVar(_))
                    && self.ty(pointee)? == Type::TraitObject =>
            {
                Type::Reference {
                    mutable: *kind == a::RefKind::Mut,
                    pointee: Box::new(Type::TraitObject),
                }
            }
            a::TyKind::Ref(_, pointee, a::RefKind::Shared)
                if matches!(pointee.kind(), a::TyKind::TypeVar(_)) =>
            {
                match self.ty(pointee)? {
                    // An instance still borrows the value, including when
                    // its type owns resources. Only callable parameters
                    // are already represented by their callable value.
                    value if value.resource_type_name().is_some() => Type::Reference {
                        mutable: false,
                        pointee: Box::new(value),
                    },
                    callable => callable,
                }
            }
            // So is a `&dyn Trait` of a crate trait.
            a::TyKind::Ref(_, pointee, kind)
                if matches!(pointee.kind(), a::TyKind::DynTrait(predicate)
                    if self.dyn_interface_trait(predicate)?.is_some()) =>
            {
                Type::Reference {
                    mutable: *kind == a::RefKind::Mut,
                    pointee: Box::new(Type::TraitObject),
                }
            }
            // A closure's state is the closure as a callable value.
            a::TyKind::Adt(r) if self.closure_state(r.id) => self.closure_state_type(r.id)?,
            // So is a function item's type, which an `impl Fn` argument has.
            a::TyKind::FnDef(binder) => self.function_item_type(&binder.skip_binder)?,
            // A `&dyn Fn(A) -> R` is a callable value, as a `fn` pointer is.
            a::TyKind::Ref(_, pointee, a::RefKind::Shared)
                if matches!(pointee.kind(), a::TyKind::DynTrait(_)) =>
            {
                let a::TyKind::DynTrait(predicate) = pointee.kind() else {
                    unreachable!()
                };
                let (parameters, result) = self.dyn_fn_signature(predicate)?;
                let scalar = |ty: &Type| ty.is_scalar();
                if !parameters.iter().all(scalar) || !(scalar(&result) || result == Type::Unit) {
                    return Err(unsupported("dyn Fn of non-scalar parameters or result"));
                }
                Type::Function {
                    parameters,
                    result: Box::new(result),
                }
                .ptr()
            }
            a::TyKind::Ref(_, pointee, kind) => Type::Reference {
                mutable: *kind == a::RefKind::Mut,
                pointee: Box::new(self.ty(pointee)?),
            },
            a::TyKind::Array(element, length, _) => Type::Array {
                element: Box::new(self.ty(element)?),
                length: length
                    .as_usize_literal()
                    .ok_or_else(|| unsupported("symbolic array length"))?
                    as u64,
            },
            a::TyKind::Adt(_) if self.enumerate_element(t).is_some() => Type::EnumerateIterator {
                element: Box::new(self.ty(self.enumerate_element(t).unwrap())?),
            },
            a::TyKind::Adt(_) if self.enumerate_option_element(t).is_some() => {
                Type::EnumerateOption {
                    element: Box::new(self.ty(self.enumerate_option_element(t).unwrap())?),
                }
            }
            a::TyKind::Adt(_) if self.shared_iterator_element(t, false).is_some() => {
                Type::SharedArrayIterator {
                    element: Box::new(self.ty(self.shared_iterator_element(t, false).unwrap())?),
                }
            }
            a::TyKind::Adt(_) if self.shared_option_element(t, false).is_some() => {
                Type::SharedArrayOption {
                    element: Box::new(self.ty(self.shared_option_element(t, false).unwrap())?),
                }
            }
            a::TyKind::Adt(_) if let Some((name, element)) = self.borrowed_iterator(t) => {
                self.borrowed_type(name, self.type_argument(element)?)?
            }
            a::TyKind::Adt(_) if self.range_element(t, false).is_some() => Type::Range {
                element: Box::new(self.ty(self.range_element(t, false).unwrap())?),
                inclusive: self.inclusive_range(t),
            },
            a::TyKind::Adt(_) if self.string_range(t).is_some() => Type::Range {
                element: Box::new(Type::Usize),
                inclusive: false,
            },
            a::TyKind::Adt(_) if self.chunk_type(t) => Type::ChunkIterator,
            a::TyKind::Adt(_) if self.chunk_option_type(t) => Type::ChunkOption,
            a::TyKind::Adt(r) if r.id == a::TypeDeclId::UNIT => Type::Unit,
            // A tuple is the value of Click's tuple datatype of its arity
            // (`design/tuples.md`, step T2).
            a::TyKind::Adt(r) if r.builtin == Some(a::BuiltinAdt::Tuple) => {
                if !r.generics.regions.is_empty() || !r.generics.const_generics.is_empty() {
                    return Err(unsupported("tuple with region or const arguments"));
                }
                let components = r
                    .generics
                    .types
                    .iter()
                    .map(|component| self.signature_type(component))
                    .collect::<Result<Vec<_>, _>>()?;
                if components.is_empty() {
                    Type::Unit
                } else if components.len() > crate::program_types::tuples::MAX_ARITY {
                    return Err(unsupported("tuple of more than 12 components"));
                } else {
                    Type::Tuple { components }
                }
            }
            // A closure that captures nothing has no state to carry.
            a::TyKind::Adt(r) if self.empty_closure_state(r.id) => Type::Unit,
            a::TyKind::FnPtr(binder) => {
                let signature = &binder.skip_binder;
                if signature.is_unsafe || signature.abi != a::Abi::Rust || signature.is_variadic {
                    return Err(unsupported("unsafe or foreign function pointer"));
                }
                let scalar = |t: &Type| t.is_scalar();
                let parameters = signature
                    .inputs
                    .iter()
                    .map(|input| self.ty(input))
                    .collect::<Result<Vec<_>, _>>()?;
                let result = self.ty(&signature.output)?;
                if !parameters.iter().all(scalar) || !(scalar(&result) || result == Type::Unit) {
                    return Err(unsupported(
                        "function pointer of non-scalar parameters or result",
                    ));
                }
                Type::Function {
                    parameters,
                    result: Box::new(result),
                }
                .ptr()
            }
            // Only a source Box has a box type resource. In particular a
            // raw pointer used as an enum argument cannot carry one.
            a::TyKind::Adt(r)
                if r.builtin == Some(a::BuiltinAdt::Box)
                    && let Some(pointee) = r.generics.types.first()
                    && self.boxable(pointee) =>
            {
                Type::Box {
                    pointee: Box::new(self.ty(pointee)?),
                }
            }
            a::TyKind::RawPtr(..) => return Err(unsupported("raw pointer type")),
            // A library enum keeps the source type of each field.
            a::TyKind::Adt(_) if let Some(payload) = self.option_payload(t) => {
                self.option_enum(self.enum_field_type(payload)?)?
            }
            a::TyKind::Adt(_) if let Some((ok, err)) = self.result_payloads(t) => {
                self.result_enum(self.enum_field_type(ok)?, self.enum_field_type(err)?)?
            }
            // A sequence may reach checked consuming glue through its
            // elements' variant fields and nested sequences.
            // Other elements obey the ordinary abstract drop restrictions.
            a::TyKind::Adt(_) if let Some((owner, element)) = self.indexed_type(t) => {
                let element = self.composable_type(element)?;
                if !element.is_scalar()
                    && !element.is_algebraic_value()
                    && !matches!(element, Type::Parameter { .. } | Type::Box { .. })
                {
                    return Err(unsupported(&format!(
                        "type `{}`: the element must have a direct value type",
                        self.describe_type(t)
                    )));
                }
                Type::Collection {
                    constructor: owner.name.into(),
                    element: Box::new(element),
                }
            }
            // An instance of a generic struct is a record of its own, named
            // with its type arguments: `Cell<T>` in generic code, `Cell<i32>`
            // in a caller.
            a::TyKind::Adt(r)
                if r.generics.const_generics.is_empty()
                    && let Some(base) = self.generic_records.get(&r.id) =>
            {
                let id = r.id;
                let arguments = r
                    .generics
                    .types
                    .iter()
                    .map(|argument| self.type_argument(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut name = base.clone();
                for argument in &arguments {
                    super::names::push_type_argument(
                        &mut name,
                        &argument.resource_type_name().ok_or_else(|| {
                            unsupported("generic struct at a type without a resource spelling")
                        })?,
                    );
                }
                self.record_struct_layout(t, id, &name);
                let spellings = self.argument_spellings(&r.generics.types);
                // One use of the instance may spell its arguments where
                // another, through a type parameter, does not.
                let mut instances = self.record_instances.borrow_mut();
                let known = instances
                    .entry(name.clone())
                    .or_insert_with(|| (id, arguments, spellings.clone()));
                if spellings.iter().all(Option::is_some) {
                    known.2 = spellings;
                }
                Type::Record { name }
            }
            a::TyKind::Adt(r) if self.enums.contains_key(&r.id) => {
                let base = &self.enums[&r.id];
                let mut name = base.clone();
                let mut arguments = Vec::new();
                for ty in &r.generics.types {
                    let argument = self.type_argument(ty)?;
                    self.register_product(ty, &argument)?;
                    let spelling = argument.resource_type_name().ok_or_else(|| {
                        unsupported("generic enum argument without a resource spelling")
                    })?;
                    super::names::push_type_argument(&mut name, &spelling);
                    arguments.push(argument);
                }
                if self.krate.type_decls[r.id].item_meta.is_local
                    && !self.enum_instances.borrow().names.contains(&name)
                {
                    self.record_local_enum(
                        r.id,
                        &name,
                        arguments,
                        self.argument_spellings(&r.generics.types),
                    )?;
                }
                Type::Enum { name }
            }
            a::TyKind::Adt(r)
                if r.generics.types.is_empty() && r.generics.const_generics.is_empty() =>
            {
                Type::Record {
                    name: self
                        .records
                        .get(&r.id)
                        .ok_or_else(|| unsupported("external aggregate"))?
                        .clone(),
                }
            }
            _ => {
                return Err(unsupported(&format!(
                    "type `{}` (raw pointers and general generics remain later work)",
                    self.describe_type(t)
                )));
            }
        })
    }
    /// The refusal of a call to `callee`, a function outside the crate the
    /// importer has no model of: `u32::min`, `core::panicking::panic`.
    fn unmodeled_call(&self, callee: &a::FunDecl) -> String {
        let path = callee
            .item_meta
            .name
            .name
            .iter()
            .map(|part| match part {
                a::PathElem::Ident(name, _) => name.clone(),
                a::PathElem::Impl(a::ImplElem::Ty(binder)) => {
                    self.describe_type(&binder.skip_binder)
                }
                // A trait method reads as its implementing type's.
                a::PathElem::Impl(a::ImplElem::Trait(id)) => self
                    .krate
                    .trait_impls
                    .get(*id)
                    .and_then(|imp| imp.impl_trait.generics.types.iter().next())
                    .map_or_else(|| "_".into(), |ty| self.describe_type(ty)),
                _ => "_".into(),
            })
            .collect::<Vec<_>>();
        // An inherent method reads as its type's: `u32::min`, not
        // `core::num::<impl u32>::min`.
        let start = callee
            .item_meta
            .name
            .name
            .iter()
            .rposition(|part| matches!(part, a::PathElem::Impl(_)))
            .unwrap_or(0);
        unsupported(&format!(
            "unmodeled external call to `{}`",
            path[start..].join("::")
        ))
    }
    /// `t` as Rust writes it, for a refusal: `RangeInclusive<u32>`,
    /// `(usize, &u8)`, `*const u8`.
    fn describe_type(&self, t: &a::Ty) -> String {
        let list = |types: &[a::Ty]| {
            types
                .iter()
                .map(|t| self.describe_type(t))
                .collect::<Vec<_>>()
                .join(", ")
        };
        match t.kind() {
            a::TyKind::Scalar(a::ScalarTy::Bool) => "bool".into(),
            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Signed(kind))) => {
                format!("{kind:?}").to_lowercase()
            }
            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(kind))) => {
                format!("{kind:?}").to_lowercase()
            }
            a::TyKind::Ref(_, pointee, kind) => format!(
                "&{}{}",
                if *kind == a::RefKind::Mut { "mut " } else { "" },
                self.describe_type(pointee)
            ),
            a::TyKind::RawPtr(pointee, kind) => format!(
                "*{} {}",
                if *kind == a::RefKind::Mut {
                    "mut"
                } else {
                    "const"
                },
                self.describe_type(pointee)
            ),
            a::TyKind::Slice(element, _) => format!("[{}]", self.describe_type(element)),
            a::TyKind::Array(element, length, _) => match length.as_usize_literal() {
                Some(length) => format!("[{}; {length}]", self.describe_type(element)),
                None => format!("[{}; _]", self.describe_type(element)),
            },
            a::TyKind::Adt(r) if r.builtin == Some(a::BuiltinAdt::Tuple) => {
                format!("({})", list(r.generics.types.as_raw_slice()))
            }
            a::TyKind::Adt(r) => {
                let name = self
                    .krate
                    .type_decls
                    .get(r.id)
                    .and_then(|decl| match decl.item_meta.name.name.last() {
                        Some(a::PathElem::Ident(name, _)) => Some(name.clone()),
                        _ => None,
                    })
                    .unwrap_or_else(|| "an unnamed type".into());
                if r.generics.types.is_empty() {
                    name
                } else {
                    format!("{name}<{}>", list(r.generics.types.as_raw_slice()))
                }
            }
            a::TyKind::Scalar(a::ScalarTy::Char) => "char".into(),
            a::TyKind::Scalar(a::ScalarTy::Float(kind)) => format!("{kind:?}").to_lowercase(),
            a::TyKind::Never => "!".into(),
            a::TyKind::FnDef(_) => "of a function item".into(),
            a::TyKind::FnPtr(_) => "of a function pointer".into(),
            a::TyKind::DynTrait(_) => "of a `dyn` trait object".into(),
            a::TyKind::TypeVar(_) => "T".into(),
            _ => "of this kind".into(),
        }
    }
    /// Best-effort lookup for rewrites that ignore unresolved calls.
    fn regular_callee(&self, call: &a::Call) -> Option<&a::FunDecl> {
        let a::FnOperand::Regular(pointer) = &call.func else {
            return None;
        };
        self.krate.fun_decls.get(self.resolve(pointer).ok()?)
    }

    fn resolve(&self, p: &a::FnPtr) -> Result<a::FunDeclId, String> {
        match p.kind.as_ref() {
            a::FnPtrKind::Fun(id) => Ok(*id),
            a::FnPtrKind::Trait(tr, method) => {
                let a::TraitRefKind::TraitImpl(r) = &tr.kind else {
                    return Err(unsupported("unresolved trait call"));
                };
                self.krate
                    .trait_impls
                    .get(r.id)
                    .and_then(|i| i.methods.get(*method))
                    .map(|m| m.skip_binder.id)
                    .ok_or_else(|| unsupported("missing trait method"))
            }
        }
    }
    /// The library Option declaration and its sole type argument.
    fn option_argument<'t>(&self, ty: &'t a::Ty) -> Option<(&a::TypeDecl, &'t a::Ty)> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return None;
        };
        let decl = self.krate.type_decls.get(r.id)?;
        let [payload] = r.generics.types.as_raw_slice() else {
            return None;
        };
        (!decl.item_meta.is_local && decl.item_meta.lang_item == Some(LangItem::Option))
            .then_some((decl, payload))
    }
    fn option_of(&self, ty: &a::Ty, payload: impl FnOnce(&a::Ty) -> bool) -> bool {
        matches!(ty.kind(), a::TyKind::Adt(r) if r.builtin.is_none())
            && self
                .option_argument(ty)
                .is_some_and(|(_, argument)| payload(argument))
    }
    /// The payload of an ordinary option, excluding iterator protocols.
    fn option_payload<'t>(&self, ty: &'t a::Ty) -> Option<&'t a::Ty> {
        let (_, payload) = self.option_argument(ty)?;
        (!self.protocol_option(ty)).then_some(payload)
    }
    /// Only compiler-selected external declarations in the name table
    /// can supply indexed owners. The type argument remains a source type.
    fn indexed_type<'t>(
        &self,
        ty: &'t a::Ty,
    ) -> Option<(super::standard_library::IndexedOwner, &'t a::Ty)> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return None;
        };
        let decl = self.krate.type_decls.get(r.id)?;
        let [element, _allocator] = r.generics.types.as_raw_slice() else {
            return None;
        };
        let path = super::names::indexed_path(&[decl.item_meta.diagnostic_item.as_deref()?])?;
        if decl.item_meta.is_local || !protocol::path(&decl.item_meta.name, path.source) {
            return None;
        }
        Some((super::standard_library::indexed_owner(path.name)?, element))
    }
    /// The `Ok` and `Err` payload types of a `core::result::Result<T, E>`.
    fn result_payloads<'t>(&self, ty: &'t a::Ty) -> Option<(&'t a::Ty, &'t a::Ty)> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return None;
        };
        let decl = self.krate.type_decls.get(r.id)?;
        let [ok, err] = r.generics.types.as_raw_slice() else {
            return None;
        };
        (!decl.item_meta.is_local
            && protocol::path(&decl.item_meta.name, &["core", "result", "Result"]))
        .then_some((ok, err))
    }
    /// Whether `ty` is an instance of a library enum: an `Option` or a
    /// `Result` the importer reads as the library's `spec enum`.
    fn library_enum(&self, ty: &a::Ty) -> bool {
        self.option_payload(ty).is_some() || self.result_payloads(ty).is_some()
    }
    fn imported_enum(&self, ty: &a::Ty) -> bool {
        matches!(ty.kind(), a::TyKind::Adt(r) if self.enums.contains_key(&r.id))
            || self.library_enum(ty)
    }
    /// The locals of `body` that hold a crate enum's discriminant, with the
    /// enum each reads.
    fn enum_discriminants(&self, body: &u::ExprBody) -> BTreeMap<a::LocalId, a::Place> {
        let mut discriminants = BTreeMap::new();
        for block in &body.body {
            for statement in &block.statements {
                if let u::StatementKind::Assign(target, a::Rvalue::Discriminant(place)) =
                    &statement.kind
                    && let a::PlaceKind::Local(local) = target.kind
                    && self.imported_enum(&place.ty)
                {
                    discriminants.insert(local, place.clone());
                }
            }
        }
        discriminants
    }
    /// The name of enum `ty`'s type, a crate enum or an `Option` or `Result`
    /// instance, and its variants. The compiler leaves the library enums'
    /// declarations opaque; `Option`'s variants are `None` and `Some(T)`,
    /// tagged 0 and 1, and `Result`'s `Ok(T)` and `Err(E)`, tagged 0 and 1.
    fn enum_variants(&self, ty: &a::Ty) -> Result<(String, Vec<EnumVariant>), String> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return Err(unsupported("enum type"));
        };
        if let Some(payload) = self.option_payload(ty) {
            let Type::Enum { name } = self.ty(ty)? else {
                unreachable!("an imported Option is an enum")
            };
            let variant = |index: usize, name: &str, fields| EnumVariant {
                id: a::VariantId::from_usize(index),
                name: name.into(),
                discriminant: a::IntegerValue::Signed(a::IntTy::Isize, index as i128),
                fields,
            };
            return Ok((
                name,
                vec![
                    variant(0, "None", vec![]),
                    variant(1, "Some", vec![payload.clone()]),
                ],
            ));
        }
        if let Some((ok, err)) = self.result_payloads(ty) {
            let Type::Enum { name } = self.ty(ty)? else {
                unreachable!("an imported Result is an enum")
            };
            let variant = |index: usize, name: &str, field: &a::Ty| EnumVariant {
                id: a::VariantId::from_usize(index),
                name: name.into(),
                discriminant: a::IntegerValue::Signed(a::IntTy::Isize, index as i128),
                fields: vec![field.clone()],
            };
            return Ok((name, vec![variant(0, "Ok", ok), variant(1, "Err", err)]));
        }
        let Type::Enum { name } = self.ty(ty)? else {
            return Err(unsupported("nonlocal enum"));
        };
        let a::TypeDeclKind::Enum(variants) = &self.krate.type_decls[r.id].kind else {
            return Err(unsupported("enum declaration"));
        };
        Ok((
            name,
            variants
                .iter()
                .map(|variant| EnumVariant {
                    id: variant.id,
                    name: variant.name.clone(),
                    discriminant: variant.discriminant,
                    fields: variant
                        .fields
                        .iter()
                        .map(|field| field.ty.clone().substitute(&r.generics))
                        .collect(),
                })
                .collect(),
        ))
    }
    /// Whether a box may hold `ty`: a crate struct, or an instance of a
    /// generic one.
    fn boxable(&self, ty: &a::Ty) -> bool {
        matches!(ty.kind(), a::TyKind::Adt(p)
            if self.records.contains_key(&p.id) || self.generic_records.contains_key(&p.id))
            // A box of a box, `Box<Box<u32>>`: the address of a box's address.
            || matches!(ty.kind(), a::TyKind::Adt(b)
                if b.builtin == Some(a::BuiltinAdt::Box)
                    && b.generics.types.first().is_some_and(|inner| self.boxable(inner)))
            // A scalar, or a type parameter, which a call's signature may
            // give a scalar, a crate struct or a box: `Box<T>` of
            // `boxed::<u32>`, of `boxed::<Marker>` or of `boxed::<Box<u32>>`.
            || matches!(self.ty(ty), Ok(resolved)
                if resolved.is_scalar()
                    || matches!(
                        resolved,
                        Type::Parameter { .. } | Type::Record { .. } | Type::Box { .. }
                    ))
    }
    /// In the imported library enums (Option and Result), each type
    /// argument is one possible payload. Crate types require their
    /// declared fields instead. Never look through an opaque owner.
    fn library_payloads<'t>(&self, ty: &'t a::Ty) -> &'t [a::Ty] {
        match ty.kind() {
            a::TyKind::Adt(r) if self.library_enum(ty) => r.generics.types.as_raw_slice(),
            _ => &[],
        }
    }
    /// A record containing an owning field needs its compiler drop glue.
    fn record_holds_box(&self, id: a::TypeDeclId) -> Result<bool, String> {
        Ok(self
            .fields(id)?
            .iter()
            .any(|field| self.holds_box(&field.ty)))
    }
    fn holds_box(&self, ty: &a::Ty) -> bool {
        matches!(ty.kind(), a::TyKind::Adt(b) if b.builtin == Some(a::BuiltinAdt::Box))
            || self.library_payloads(ty).iter().any(|p| self.holds_box(p))
    }
    fn held_collection(&self, ty: &a::Ty) -> Option<super::standard_library::IndexedOwner> {
        self.indexed_type(ty).map(|(owner, _)| owner).or_else(|| {
            self.library_payloads(ty)
                .iter()
                .find_map(|p| self.held_collection(p))
        })
    }
    /// Whether a drop of a value of `ty` is the abstract drop: `ty` is a
    /// crate struct with no `Drop` of its own and no glue the import checks,
    /// one of whose fields is a parameter value or holds an indexed owner.
    fn drops_abstractly(&self, ty: &a::Ty) -> Result<bool, String> {
        let Ok(id) = self.struct_id(ty) else {
            return Ok(false);
        };
        if self.drop_types.through_fields.contains(&id) && !self.drop_glues.contains_key(&id) {
            return Err(unsupported(
                "record field cleanup needs a checked Drop call",
            ));
        }
        if self.destructors.contains_key(&id) || self.drop_glues.contains_key(&id) {
            return Ok(false);
        }
        Ok(self.fields(id)?.iter().any(|field| {
            matches!(field.ty.kind(), a::TyKind::TypeVar(_))
                || self.held_collection(&field.ty).is_some()
        }))
    }
    /// The drop of the value of type `ty` in a box, before the box is
    /// freed: the drop a local of that type has. A record runs its
    /// destructor, a type parameter's value or a generic struct the
    /// abstract drop, `mem::drop<T>`, and a box in the box Rust's box drop
    /// again; a scalar or `Copy` value has none.
    fn value_drop(&self, ty: &a::Ty) -> Result<out::ValueDrop, String> {
        let value_type = self.ty(ty)?;
        Ok(match &value_type {
            Type::Parameter { name } if self.copy_parameters.borrow().contains(name) => {
                out::ValueDrop::Nothing
            }
            Type::Collection { element, .. }
                if let Some(action) = self.collection_drop(ty, element)? =>
            {
                action
            }
            Type::Parameter { .. } | Type::Collection { .. } => {
                self.owner_library_function(super::standard_library::MEM_DROP, &value_type);
                out::ValueDrop::Abstract { value_type }
            }
            Type::Box { pointee } => {
                let a::TyKind::Adt(boxed) = ty.kind() else {
                    return Err(unsupported("drop of a raw pointer"));
                };
                let inner = boxed
                    .generics
                    .types
                    .first()
                    .ok_or_else(|| unsupported("box without a pointee"))?;
                self.owner_library_function(super::standard_library::BOX_DROP, pointee);
                out::ValueDrop::Box {
                    record: boxed_type_name(pointee),
                    contents: Box::new(self.value_drop(inner)?),
                    value_type,
                }
            }
            Type::Enum { .. } => {
                let (name, variants) = self.enum_variants(ty)?;
                let variants = variants
                    .into_iter()
                    .map(|variant| {
                        let fields = variant
                            .fields
                            .iter()
                            .map(|field| self.payload_drop(field))
                            .collect::<Result<Vec<_>, _>>()?;
                        Ok((variant.name, fields))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                let destructor = self.enum_destructor(ty, &name)?;
                out::ValueDrop::Enum {
                    name,
                    destructor,
                    variants,
                }
            }
            Type::Record { .. } if self.drops_abstractly(ty)? => {
                self.owner_library_function(super::standard_library::MEM_DROP, &value_type);
                out::ValueDrop::Abstract { value_type }
            }
            Type::Record { name } => {
                // An instance of a generic struct's glue is declared where a
                // drop names it.
                let glue = self.drop_glue_of(ty)?;
                let id = self.struct_id(ty)?;
                if glue.is_some() || self.destructors.contains_key(&id) {
                    out::ValueDrop::Destructor {
                        record: name.clone(),
                    }
                } else if self.record_has_drop_glue(ty)? {
                    return Err(unsupported("box of a record whose drop is not imported"));
                } else {
                    out::ValueDrop::Nothing
                }
            }
            _ => out::ValueDrop::Nothing,
        })
    }
    /// A type argument where only abstract destruction is available.
    /// The contract of `mem::drop<T>` consumes `T(x)` and states no other
    /// effect. Sites that can account for user code use composable_type.
    fn type_argument(&self, ty: &a::Ty) -> Result<Type, String> {
        if self.drop_runs_crate_code(ty) {
            return Err(unsupported(&format!(
                "type parameter instantiated at `{}`, whose drop runs the crate's \
                 `Drop` or frees its box fields",
                self.describe_type(ty)
            )));
        }
        self.ty(ty)
    }
    /// Follow the actual arguments as well as the declared field types.
    /// Neither can hide a checked destructor behind an abstract drop.
    fn drop_runs_crate_code(&self, ty: &a::Ty) -> bool {
        let a::TyKind::Adt(r) = ty.kind() else {
            return false;
        };
        if self.drop_types.explicit.contains(&r.id)
            || self.drop_types.through_fields.contains(&r.id)
            || self.record_holds_box(r.id) == Ok(true)
        {
            return true;
        }
        r.generics
            .types
            .iter()
            .any(|argument| self.drop_runs_crate_code(argument))
    }
    /// Like record glue, a method on an enum may be needed at different
    /// arguments in the caller than in the checked implementation.
    fn enum_destructor(&self, ty: &a::Ty, name: &str) -> Result<Option<String>, String> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return Ok(None);
        };
        if !self.drop_types.explicit.contains(&r.id) {
            return Ok(None);
        }
        let method = *self
            .destructors
            .get(&r.id)
            .ok_or_else(|| unsupported("enum Drop method not imported"))?;
        self.destructor_instance(
            method,
            RustDestructor::Drop(name.to_owned()),
            r.generics.types.iter(),
        )
        .map(Some)
    }

    /// Register the destructor of this concrete or abstract record instance
    /// if its fields need compiler-provided destruction.
    fn drop_glue_of(&self, ty: &a::Ty) -> Result<Option<String>, String> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return Ok(None);
        };
        let Some(&glue) = self.drop_glues.get(&r.id) else {
            return Ok(None);
        };
        let Type::Record { name } = self.ty(ty)? else {
            return Err(unsupported("drop glue of a non-record"));
        };
        self.destructor_instance(glue, RustDestructor::Glue(name), r.generics.types.iter())
            .map(Some)
    }

    /// An instance uses the contract of the checked generic method with
    /// the receiver's type arguments, just like an ordinary generic call.
    fn destructor_instance<'a>(
        &self,
        method: a::FunDeclId,
        target: RustDestructor,
        arguments: impl Iterator<Item = &'a a::Ty>,
    ) -> Result<String, String> {
        let function = target.contract_name();
        if self.functions[&method] != function {
            let types = arguments
                .map(|argument| self.ty(argument).map(Some))
                .collect::<Result<Vec<_>, _>>()?;
            self.generic_instances
                .borrow_mut()
                .insert(GenericInstanceTarget::Destructor(target), (method, types));
        }
        Ok(function)
    }

    /// Whether dropping a value of the crate struct `ty` runs code: its own
    /// `Drop`, or a field's drop, a box's or a struct's that runs code.
    fn record_has_drop_glue(&self, ty: &a::Ty) -> Result<bool, String> {
        let id = self.struct_id(ty)?;
        if self.destructors.contains_key(&id) || self.drop_glues.contains_key(&id) {
            return Ok(true);
        }
        for field in self.fields(id)? {
            if self.holds_box(&field.ty)
                || (matches!(self.ty(&field.ty)?, Type::Record { .. })
                    && self.record_has_drop_glue(&field.ty)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn record_id(&self, ty: &a::Ty) -> Result<a::TypeDeclId, String> {
        match ty.kind() {
            a::TyKind::Adt(r) if self.records.contains_key(&r.id) => Ok(r.id),
            _ => Err(unsupported("nonlocal record")),
        }
    }
    /// The importer name of the crate struct `ty` is, `Wrap<u32>` for an
    /// instance of a generic struct, when it is one.
    fn object_record(&self, ty: &a::Ty) -> Option<String> {
        self.struct_id(ty).ok()?;
        match self.ty(ty) {
            Ok(Type::Record { name }) => Some(name),
            _ => None,
        }
    }
    /// The struct of `ty`, an instance of a generic struct included.
    fn struct_id(&self, ty: &a::Ty) -> Result<a::TypeDeclId, String> {
        match ty.kind() {
            a::TyKind::Adt(r)
                if self.records.contains_key(&r.id) || self.generic_records.contains_key(&r.id) =>
            {
                Ok(r.id)
            }
            _ => Err(unsupported("nonlocal record")),
        }
    }
    fn fields(
        &self,
        id: a::TypeDeclId,
    ) -> Result<&charon_lib::ids::IndexVec<a::FieldId, a::Field>, String> {
        match &self
            .krate
            .type_decls
            .get(id)
            .ok_or_else(|| unsupported("missing record"))?
            .kind
        {
            a::TypeDeclKind::Struct(fields) => Ok(fields),
            _ => Err(unsupported("non-struct aggregate")),
        }
    }
}

/// Refuses a tuple a function takes or returns unless its components are
/// integers, `bool`s, `&str` and slices of integers, which a contract's `fn`
/// signature spells (`design/tuples.md`, steps T2 and T3). A slice is the
/// address and length of the range it borrows and owns nothing itself, so
/// a pair of them, as `split_at` and `split_at_mut` return, crosses a
/// boundary as a pair of integers does: a write through a mutable one uses
/// the `owns` its holder has of the range. A tuple holding any other borrow
/// stays inside a body. Generic split results are checked separately by
/// returned loan analysis, which requires one vector origin per field.
fn boundary_tuple(ty: &Type) -> Result<(), String> {
    let component = |component: &Type| {
        component.is_scalar()
            || component
                .as_slice_ref()
                .is_some_and(|(element, _)| element.is_integer())
            || component.is_str_ref()
    };
    match ty {
        Type::Tuple { components } if !components.iter().all(component) => Err(unsupported(
            "a tuple of other than integers, `bool`s, `&str` and slices of integers at a function \
             boundary",
        )),
        _ => Ok(()),
    }
}

struct BodyAdapter<'a, 'b> {
    next_literal: std::cell::Cell<u32>,
    adapter: &'a Adapter<'b>,
    /// Whether the body is the compiler's drop glue of a crate struct.
    drop_glue: bool,
    body: &'a u::ExprBody,
    plumbing: closures::ClosurePlumbing,
    names: BTreeMap<a::LocalId, MirLocalId>,
    /// The locals whose source name is bound more than once: each one's
    /// storage starts where rustc's does, so its declaration does too.
    spelled: BTreeSet<a::LocalId>,
    iterator_refs: BTreeMap<a::LocalId, a::LocalId>,
    iterator_discriminants: BTreeMap<a::LocalId, a::LocalId>,
    /// The locals that hold a crate enum's discriminant, `_2 = @discriminant(s)`,
    /// with the enum they read: a `match` switches on the enum itself.
    enum_discriminants: BTreeMap<a::LocalId, a::Place>,
    /// The locals a crate struct reference is unsized into a `&dyn` crate
    /// trait for.
    unsized_objects: BTreeMap<a::LocalId, (String, (a::TraitDeclId, String), bool)>,
    /// The pack, unpack, and argument of each object the block's call makes
    /// from a crate struct reference.
    coercions: std::cell::RefCell<Vec<traits::ObjectCoercion>>,
}
impl BodyAdapter<'_, '_> {
    /// Named interpretations for compiler-resolved slice length and unsigned From.
    fn modeled_call(&self, t: &u::Terminator) -> Result<Option<S>, String> {
        // A call through a `&dyn Fn` is no modeled library call.
        if let u::TerminatorKind::Call { call, .. } = &t.kind
            && let a::FnOperand::Regular(pointer) = &call.func
            && self.adapter.is_dyn_fn_call(pointer)
        {
            return Ok(None);
        }
        // Nor is a call through a crate trait.
        if let u::TerminatorKind::Call { call, .. } = &t.kind {
            match &call.func {
                a::FnOperand::Regular(pointer)
                    if self.adapter.interface_call(pointer)?.is_some() =>
                {
                    return Ok(None);
                }
                a::FnOperand::Dynamic(pointer) if self.adapter.vtable_call(pointer)?.is_some() => {
                    return Ok(None);
                }
                _ => {}
            }
        }
        if let Some(protocol::BorrowedProtocolCall::Next {
            source,
            option,
            shared,
        }) = self.adapter.borrowed_protocol_call(t)?
        {
            let source = self.body.locals.locals[source].index;
            let root = self.iterator_refs.get(&source).copied().unwrap_or(source);
            let iterator = self.local(root)?;
            let option = self.local(option)?;
            return Ok(Some(if shared {
                S::SharedArrayNext {
                    iterator,
                    option: Some(option),
                    payload: None,
                    taken: None,
                }
            } else {
                S::ChunkNext {
                    iterator,
                    option: Some(option),
                    payload: None,
                    taken: None,
                }
            }));
        }
        for recognize in [
            Self::enumerate_call,
            Self::range_call,
            Self::shared_array_call,
            Self::chunk_call,
            Self::user_iterator_into_iter,
        ] {
            if let Some(statement) = recognize(self, t)? {
                return Ok(Some(statement));
            }
        }
        let u::TerminatorKind::Call { call, .. } = &t.kind else {
            return Ok(None);
        };
        let a::FnOperand::Regular(ptr) = &call.func else {
            return Ok(None);
        };
        let id = self.adapter.resolve(ptr)?;
        let callee = self
            .adapter
            .krate
            .fun_decls
            .get(id)
            .ok_or_else(|| unsupported("missing call definition"))?;
        if callee.item_meta.lang_item == Some(LangItem::SliceLen) {
            let [argument] = call.args.as_slice() else {
                return Err(unsupported("slice len arity"));
            };
            let signature = matches!(callee.signature.inputs.as_slice(), [input]
                if matches!(input.kind(), a::TyKind::Ref(_, pointee, a::RefKind::Shared)
                    if matches!(pointee.kind(), a::TyKind::Slice(element, _)
                        if matches!(element.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == 0 && id.index() == 0))));
            if callee.item_meta.is_local
                || !matches!(callee.src, a::FunSource::Normal)
                || callee.signature.is_unsafe
                || callee.signature.is_variadic
                || callee.signature.abi != a::Abi::Rust
                || call.safety == a::CallSafety::Unsafe
                || callee.generics.types.len() != 1
                || !callee.generics.const_generics.is_empty()
                || !signature
                || self.adapter.ty(&callee.signature.output)? != Type::Usize
                || ptr.generics.types.len() != 1
                || !ptr.generics.const_generics.is_empty()
                || self.adapter.ty(argument.ty())?.as_slice_ref()
                    != Some((&self.adapter.ty(&ptr.generics.types[0])?, false))
                || self.adapter.ty(&call.dest.ty)? != Type::Usize
            {
                return Err(unsupported("slice len declaration/type mismatch"));
            }
            return Ok(Some(S::Assign {
                target: self.place(&call.dest)?,
                value: E::SliceLength {
                    slice: Box::new(self.operand(argument)?),
                },
            }));
        }
        let a::FunSource::TraitImpl {
            trait_ref,
            impl_ref,
            item_id,
            ..
        } = &callee.src
        else {
            return Ok(None);
        };
        let tr = self
            .adapter
            .krate
            .trait_decls
            .get(trait_ref.id)
            .ok_or_else(|| unsupported("missing conversion trait"))?;
        if tr.item_meta.diagnostic_item.as_deref() != Some("From") {
            return Ok(None);
        }
        let imp = self
            .adapter
            .krate
            .trait_impls
            .get(impl_ref.id)
            .ok_or_else(|| unsupported("missing conversion implementation"))?;
        let [argument] = call.args.as_slice() else {
            return Err(unsupported("integer From arity"));
        };
        let source = self.adapter.ty(argument.ty())?;
        let destination = self.adapter.ty(&call.dest.ty)?;
        let generic_identity = source == destination
            && callee.generics.types.len() == 1
            && imp.generics.types.len() == 1
            && ptr.generics.types.len() == 1
            && ptr.generics.types.iter().next() == Some(&call.dest.ty)
            && imp.impl_trait.generics.types.len() == 2
            && imp.impl_trait.generics.types.iter().all(|ty| {
                matches!(ty.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id))
                    if depth.index == 0 && id.index() == 0)
            })
            && callee.signature.inputs.len() == 1
            && callee.signature.inputs[0] == callee.signature.output
            && matches!(callee.signature.output.kind(),
                a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id))
                    if depth.index == 0 && id.index() == 0);
        let concrete_conversion = callee.generics.types.is_empty()
            && imp.generics.types.is_empty()
            && ptr.generics.types.is_empty()
            && imp.impl_trait.generics.types.len() == 2
            && imp
                .impl_trait
                .generics
                .types
                .iter()
                .eq([&call.dest.ty, argument.ty()])
            && callee.signature.inputs.as_slice() == [argument.ty().clone()]
            && callee.signature.output == call.dest.ty;
        if callee.item_meta.is_local
            || imp.item_meta.is_local
            || tr.item_meta.is_local
            || call.safety == a::CallSafety::Unsafe
            || callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || !callee.generics.const_generics.is_empty()
            || !imp.generics.const_generics.is_empty()
            || !ptr.generics.const_generics.is_empty()
            || tr
                .methods
                .get(*item_id)
                .is_none_or(|method| method.skip_binder.name.0.as_str() != "from")
            || imp.impl_trait.id != trait_ref.id
            || imp
                .methods
                .get(*item_id)
                .is_none_or(|method| method.skip_binder.id != id)
            || !(concrete_conversion || generic_identity)
            || !source.converts_losslessly_to(&destination)
        {
            return Err(unsupported("integer From implementation/type mismatch"));
        }
        Ok(Some(S::Assign {
            target: self.place(&call.dest)?,
            value: E::IntegerFrom {
                value: Box::new(self.operand(argument)?),
                source_type: source,
                value_type: destination,
            },
        }))
    }
    fn local(&self, id: a::LocalId) -> Result<MirLocalId, String> {
        self.names
            .get(&id)
            .cloned()
            .ok_or_else(|| unsupported("unknown local identity"))
    }
    fn place(&self, p: &a::Place) -> Result<E, String> {
        if let Some(value) = self.iterator_projection(p)? {
            return Ok(value);
        }
        Ok(match &p.kind {
            a::PlaceKind::Local(id) => E::Local {
                name: self.local(*id)?,
            },
            a::PlaceKind::Projection(base, a::ProjectionElem::PtrMetadata)
                if self.adapter.ty(&base.ty)?.is_wide_reference()
                    && self.adapter.ty(&p.ty)? == Type::Usize =>
            {
                E::SliceLength {
                    slice: Box::new(self.place(base)?),
                }
            }
            a::PlaceKind::Projection(base, a::ProjectionElem::Deref)
                if self.adapter.box_access_type(&base.ty)?.is_wide_reference() =>
            {
                self.place(base)?
            }
            a::PlaceKind::Projection(base, a::ProjectionElem::Deref)
                if matches!(base.ty.kind(), a::TyKind::Ref(..))
                    || matches!(self.adapter.box_access_type(&base.ty)?, Type::Box { .. }) =>
            {
                E::Deref {
                    reference: Box::new(self.place(base)?),
                    value_type: self.adapter.ty(&p.ty)?,
                }
            }
            a::PlaceKind::Projection(base, a::ProjectionElem::Field(Some(variant), field))
                if matches!(self.adapter.ty(&base.ty)?, Type::Enum { .. }) =>
            {
                let (name, variants) = self.adapter.enum_variants(&base.ty)?;
                let declared = variants
                    .get(variant.index())
                    .ok_or_else(|| unsupported("invalid enum variant"))?;
                let field_type = declared
                    .fields
                    .get(field.index())
                    .ok_or_else(|| unsupported("invalid enum field"))?;
                if self.adapter.ty(&p.ty)? != self.adapter.ty(field_type)? {
                    return Err(unsupported("enum field projection type mismatch"));
                }
                E::EnumField {
                    base: Box::new(self.place(base)?),
                    name,
                    variant: declared.name.clone(),
                    index: field.index(),
                }
            }
            // A tuple's component, `t.0`, is its datatype's field.
            a::PlaceKind::Projection(base, a::ProjectionElem::Field(None, field))
                if let Type::Tuple { components } = self.adapter.ty(&base.ty)? =>
            {
                if components.get(field.index()) != Some(&self.adapter.signature_type(&p.ty)?) {
                    return Err(unsupported("tuple component projection type mismatch"));
                }
                E::TupleField {
                    base: Box::new(self.place(base)?),
                    components,
                    index: field.index(),
                }
            }
            a::PlaceKind::Projection(base, a::ProjectionElem::Field(None, field)) => {
                let id = self.adapter.struct_id(&base.ty)?;
                let declaration = self
                    .adapter
                    .fields(id)?
                    .get(*field)
                    .ok_or_else(|| unsupported("invalid field"))?;
                // A generic struct's field type names the struct's own
                // parameters; the instance's arguments replace them.
                let a::TyKind::Adt(instance) = base.ty.kind() else {
                    return Err(unsupported("nonlocal record"));
                };
                let declared = declaration.ty.clone().substitute(&instance.generics);
                if self.adapter.ty(&p.ty)? != self.adapter.ty(&declared)? {
                    return Err(unsupported("field projection type mismatch"));
                }
                let Type::Record { name: record } = self.adapter.ty(&base.ty)? else {
                    return Err(unsupported("nonlocal record"));
                };
                let base = self.place(base)?;
                if matches!(base, E::EnumField { .. }) {
                    E::EnumField {
                        name: record,
                        base: Box::new(base),
                        variant: self.adapter.product_constructor(id)?,
                        index: field.index(),
                    }
                } else {
                    E::Field {
                        base: Box::new(base),
                        record,
                        field: declaration.name.clone(),
                    }
                }
            }
            a::PlaceKind::Projection(
                base,
                a::ProjectionElem::Index {
                    offset,
                    from_end: false,
                },
            ) if matches!(base.ty.kind(), a::TyKind::Array(..) | a::TyKind::Slice(..)) => {
                E::Index {
                    slice: Box::new(self.place(base)?),
                    index: Box::new(self.operand(offset)?),
                }
            }
            _ => return Err(unsupported("place projection")),
        })
    }
    fn constant(&self, c: &a::ConstantExpr) -> Result<E, String> {
        Ok(match c.kind() {
            a::ConstantExprKind::Global(reference) => {
                return self.adapter.constant_read(reference, c.ty());
            }
            a::ConstantExprKind::Str(text) if matches!(c.ty().kind(), a::TyKind::Ref(_, pointee, a::RefKind::Shared) if str_type(pointee)) =>
            {
                let ordinal = self.next_literal.get();
                self.next_literal
                    .set(ordinal.checked_add(1).ok_or("too many string literals")?);
                E::StringLiteral {
                    ordinal,
                    text: text.clone(),
                }
            }
            a::ConstantExprKind::Bool(value) => E::Boolean { value: *value },
            a::ConstantExprKind::Integer(a::IntegerValue::Signed(a::IntTy::I32, value)) => {
                E::Integer {
                    value: i32::try_from(*value)
                        .map_err(|_| unsupported("invalid i32 constant"))?,
                }
            }
            a::ConstantExprKind::Integer(a::IntegerValue::Unsigned(a::UIntTy::Usize, value)) => {
                E::UsizeInteger {
                    value: u64::try_from(*value)
                        .map_err(|_| unsupported("invalid usize constant"))?,
                }
            }
            a::ConstantExprKind::Integer(a::IntegerValue::Unsigned(_, value)) => {
                E::UnsignedInteger {
                    value: u64::try_from(*value)
                        .map_err(|_| unsupported("large unsigned constant"))?,
                    value_type: self.adapter.ty(c.ty())?,
                }
            }
            a::ConstantExprKind::Integer(a::IntegerValue::Signed(_, value)) => E::SignedInteger {
                value: i64::try_from(*value).map_err(|_| unsupported("large signed constant"))?,
                value_type: self.adapter.ty(c.ty())?,
            },
            _ => return Err(unsupported("constant")),
        })
    }
    /// A call through a function-pointer local, `f(x)`: scalar arguments,
    /// the pointer's own parameter types, and a local destination.
    fn pointer_call(
        &self,
        pointer: &a::Operand,
        call: &a::Call,
        target: u::BlockId,
    ) -> Result<T, String> {
        self.pointer_call_with(pointer, &call.args, call, target)
    }
    fn pointer_call_with(
        &self,
        pointer: &a::Operand,
        args: &[a::Operand],
        call: &a::Call,
        target: u::BlockId,
    ) -> Result<T, String> {
        let (a::Operand::Move(place) | a::Operand::Copy(place)) = pointer else {
            return Err(unsupported("call through a constant function pointer"));
        };
        let a::PlaceKind::Local(local) = place.kind else {
            return Err(unsupported("call through a projected function pointer"));
        };
        let callback = self.adapter.ty(&place.ty)?;
        let Some((parameters, result)) = callback.callback() else {
            return Err(unsupported("indirect call through a non-function-pointer"));
        };
        let a::PlaceKind::Local(dest) = call.dest.kind else {
            return Err(unsupported("projected call destination"));
        };
        if call.safety == a::CallSafety::Unsafe
            || args.len() != parameters.len()
            || self.adapter.ty(&call.dest.ty)? != *result
        {
            return Err(unsupported(
                "function pointer call signature/destination type",
            ));
        }
        let arguments = args
            .iter()
            .zip(parameters)
            .map(|(argument, parameter)| {
                if self.adapter.ty(argument.ty())? != *parameter {
                    return Err(unsupported("function pointer call operand type"));
                }
                self.operand(argument)
            })
            .collect::<Result<_, String>>()?;
        Ok(T::Call {
            function: MirCallee::Pointer {
                local: self.local(local)?,
            },
            arguments,
            owned_arguments: Vec::new(),
            destination: Some(self.local(dest)?),
            target: target.index(),
            result: None,
        })
    }
    /// Moving a record into a variant packs its fields into one value.
    /// The source object's storage still ends at its compiler storage event.
    fn enum_operand(&self, operand: &a::Operand) -> Result<E, String> {
        if let a::Operand::Move(place) | a::Operand::Copy(place) = operand
            && let Type::Record { name } = self.adapter.ty(&place.ty)?
        {
            let base = self.place(place)?;
            if matches!(base, E::EnumField { .. }) {
                return Ok(base);
            }
            let id = self.adapter.struct_id(&place.ty)?;
            let fields = self
                .adapter
                .fields(id)?
                .iter()
                .map(|field| E::Field {
                    base: Box::new(base.clone()),
                    record: name.clone(),
                    field: field.name.clone(),
                })
                .collect();
            return Ok(E::EnumConstruct {
                name,
                variant: self.adapter.product_constructor(id)?,
                fields,
            });
        }
        self.operand(operand)
    }

    fn operand(&self, op: &a::Operand) -> Result<E, String> {
        match op {
            a::Operand::Copy(p) | a::Operand::Move(p) => {
                if let a::PlaceKind::Global(reference) = &p.kind {
                    return self.adapter.constant_read(reference, &p.ty);
                }
                if matches!(self.adapter.ty(&p.ty)?, Type::Record { .. }) {
                    return Err(unsupported("aggregate operand without a move event"));
                }
                self.place(p)
            }
            // A function item passed for an `impl Fn` parameter is its
            // address, as a closure that captures nothing is.
            a::Operand::Const(c) if matches!(c.kind(), a::ConstantExprKind::FnDef(_)) => {
                let a::ConstantExprKind::FnDef(pointer) = c.kind() else {
                    unreachable!()
                };
                self.function_item_address(pointer, c.ty())
            }
            a::Operand::Const(c) => self.constant(c),
        }
    }
    /// The address of the crate function item `pointer` names, as a value of
    /// type `ty`.
    fn function_item_address(&self, pointer: &a::FnPtr, ty: &a::Ty) -> Result<E, String> {
        if !pointer.generics.types.is_empty() {
            return Err(unsupported("function pointer to a generic function"));
        }
        let id = self.adapter.resolve(pointer)?;
        Ok(E::FunctionAddress {
            function: self
                .adapter
                .functions
                .get(&id)
                .or_else(|| self.adapter.closure_shims.get(&id))
                .ok_or_else(|| unsupported("function pointer to an unmodeled function"))?
                .clone(),
            value_type: self.adapter.ty(ty)?,
        })
    }
    fn rvalue(&self, v: &a::Rvalue, ty: &a::Ty) -> Result<E, String> {
        Ok(match v {
            // `transmute::<Unique<R>, *const R>(b.0)`: the compiler reads a
            // box through its own pointer, which is the box's address.
            a::Rvalue::UnaryOp(
                a::UnOp::Cast(a::CastKind::Transmute(..)),
                a::Operand::Copy(place) | a::Operand::Move(place),
            ) if let a::PlaceKind::Projection(boxed, a::ProjectionElem::Field(None, field)) =
                &place.kind
                && field.index() == 0
                && let Ok(Type::Box { pointee }) = self.adapter.ty(&boxed.ty)
                && matches!(ty.kind(), a::TyKind::RawPtr(..))
                && self.adapter.box_access_type(ty)? == (Type::Box { pointee }) =>
            {
                self.place(boxed)?
            }
            // `transmute::<NonNull<R>, *const R>(b.0.0)`, the pointer inside
            // a box's `Unique`, is the box's address too.
            a::Rvalue::UnaryOp(
                a::UnOp::Cast(a::CastKind::Transmute(..)),
                a::Operand::Copy(place) | a::Operand::Move(place),
            ) if let a::PlaceKind::Projection(unique, a::ProjectionElem::Field(None, inner)) =
                &place.kind
                && inner.index() == 0
                && let a::PlaceKind::Projection(boxed, a::ProjectionElem::Field(None, field)) =
                    &unique.kind
                && field.index() == 0
                && let Type::Box { pointee } = self.adapter.ty(&boxed.ty)?
                && matches!(ty.kind(), a::TyKind::RawPtr(..))
                && self.adapter.box_access_type(ty)? == (Type::Box { pointee }) =>
            {
                self.place(boxed)?
            }
            a::Rvalue::Use(op, _) => self.operand(op)?,
            a::Rvalue::Len(place, _, _)
                if matches!(place.ty.kind(), a::TyKind::Slice(..))
                    && self.adapter.ty(ty)? == Type::Usize =>
            {
                E::SliceLength {
                    slice: Box::new(self.place(place)?),
                }
            }
            a::Rvalue::Repeat(value, _, length, _) => E::Repeat {
                value: Box::new(self.operand(value)?),
                length: length
                    .as_usize_literal()
                    .ok_or_else(|| unsupported("symbolic array repeat"))?
                    as u64,
            },
            a::Rvalue::Aggregate(a::AggregateKind::Adt(r, Some(variant), None), fields)
                if self.adapter.enums.contains_key(&r.id) || self.adapter.library_enum(ty) =>
            {
                let (name, variants) = self.adapter.enum_variants(ty)?;
                let declared = variants
                    .get(variant.index())
                    .ok_or_else(|| unsupported("invalid enum variant"))?;
                if declared.fields.len() != fields.len() {
                    return Err(unsupported("enum constructor arity"));
                }
                E::EnumConstruct {
                    name,
                    variant: declared.name.clone(),
                    fields: fields
                        .iter()
                        .map(|field| self.enum_operand(field))
                        .collect::<Result<_, _>>()?,
                }
            }
            // A tuple, `(i, x)`, is its datatype's one constructor.
            a::Rvalue::Aggregate(a::AggregateKind::Adt(r, None, None), fields)
                if r.builtin == Some(a::BuiltinAdt::Tuple)
                    && let Type::Tuple { components } = self.adapter.ty(ty)? =>
            {
                if components.len() != fields.len() {
                    return Err(unsupported("tuple constructor arity"));
                }
                E::TupleConstruct {
                    components,
                    fields: fields
                        .iter()
                        .map(|field| self.operand(field))
                        .collect::<Result<_, _>>()?,
                }
            }
            a::Rvalue::Aggregate(a::AggregateKind::Array(..), elements) => E::Array {
                elements: elements
                    .iter()
                    .map(|value| self.operand(value))
                    .collect::<Result<_, _>>()?,
            },
            a::Rvalue::Ref { place, .. } if self.trait_object_reborrow(place)?.is_some() => {
                self.trait_object_reborrow(place)?.expect("checked")
            }
            // A reference to a crate struct unsized to a `&dyn` crate trait
            // is the same reference.
            a::Rvalue::UnaryOp(
                a::UnOp::Cast(a::CastKind::Unsize(source, _, a::UnsizingMetadata::VTable(..))),
                op,
            ) if matches!(self.adapter.ty(ty)?, Type::Reference { pointee, .. } if *pointee == Type::TraitObject) =>
            {
                let (
                    Type::Reference { mutable, pointee },
                    Type::Reference {
                        mutable: unsized_mutable,
                        ..
                    },
                ) = (self.adapter.ty(source)?, self.adapter.ty(ty)?)
                else {
                    return Err(unsupported("dyn unsize source"));
                };
                if !matches!(*pointee, Type::Record { .. })
                    || mutable != unsized_mutable
                    || self.adapter.ty(op.ty())? != self.adapter.ty(source)?
                {
                    return Err(unsupported(
                        "dyn unsize of a value other than a crate struct reference",
                    ));
                }
                self.operand(op)?
            }
            a::Rvalue::Ref {
                place,
                kind,
                ptr_metadata,
            } if matches!(place.ty.kind(), a::TyKind::Slice(..)) || str_type(&place.ty) => {
                let a::PlaceKind::Projection(base, a::ProjectionElem::Deref) = &place.kind else {
                    return Err(unsupported("slice reborrow place"));
                };
                let source = self.adapter.ty(&base.ty)?;
                let destination = self.adapter.ty(ty)?;
                let mutable = matches!(kind, a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut);
                let compatible = match (source.as_slice_ref(), destination.as_slice_ref()) {
                    (Some((src, src_mut)), Some((dst, dst_mut))) => {
                        dst_mut == mutable && (!mutable || src_mut) && src == dst
                    }
                    _ if matches!(source, Type::Borrowed { .. }) => {
                        source == destination
                            && matches!(ty.kind(), a::TyKind::Ref(_, _, k) if (*k == a::RefKind::Mut) == mutable)
                    }
                    _ => source.is_str_ref() && destination.is_str_ref() && !mutable,
                };
                if !matches!(
                    kind,
                    a::BorrowKind::Shared | a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut
                ) || !compatible
                    || !matches!(base.ty.kind(), a::TyKind::Ref(_, pointee, _) if pointee == &place.ty)
                    || !matches!(ptr_metadata, a::Operand::Copy(p) | a::Operand::Move(p)
                        if matches!(&p.kind, a::PlaceKind::Projection(metadata_base, a::ProjectionElem::PtrMetadata) if metadata_base == base)
                            && self.adapter.ty(&p.ty)? == Type::Usize)
                {
                    return Err(unsupported("slice reborrow pointer/metadata/type mismatch"));
                }
                if matches!(source, Type::Borrowed { .. }) {
                    // Reborrow the same opaque slice value, never its address.
                    self.place(base)?
                } else {
                    E::Borrow {
                        place: Box::new(self.place(base)?),
                        value_type: destination,
                    }
                }
            }
            a::Rvalue::Ref {
                place,
                kind:
                    kind @ (a::BorrowKind::Shared | a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut),
                ptr_metadata,
            } if ptr_metadata.ty().is_unit() => {
                let destination = self.adapter.ty(ty)?;
                let source = self.adapter.ty(&place.ty)?;
                let mutable = matches!(kind, a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut);
                if !matches!(&destination, Type::Reference { mutable: m, pointee } if *m == mutable && **pointee == source)
                {
                    return Err(unsupported("borrow kind/pointee/type mismatch"));
                }
                // A generic slice is a handle. Index the handle directly,
                // without materializing an unsized slice value.
                let borrowed = if let a::PlaceKind::Projection(
                    slice,
                    a::ProjectionElem::Index {
                        offset,
                        from_end: false,
                    },
                ) = &place.kind
                    && let a::PlaceKind::Projection(base, a::ProjectionElem::Deref) = &slice.kind
                    && matches!(slice.ty.kind(), a::TyKind::Slice(..))
                    && let Some((element, access)) = self.adapter.ty(&base.ty)?.slice_handle()
                {
                    if *element != source
                        || access != mutable
                        || self.adapter.ty(offset.ty())? != Type::Usize
                    {
                        return Err(unsupported("slice element borrow type mismatch"));
                    }
                    E::Index {
                        slice: Box::new(self.place(base)?),
                        index: Box::new(self.operand(offset)?),
                    }
                } else {
                    self.place(place)?
                };
                E::Borrow {
                    place: Box::new(borrowed),
                    value_type: destination,
                }
            }
            a::Rvalue::UnaryOp(a::UnOp::Not, op) => match self.adapter.ty(op.ty())? {
                Type::Bool => E::Not {
                    value: Box::new(self.operand(op)?),
                },
                value_type
                    if value_type.is_integer() && !matches!(value_type, Type::I8 | Type::I16) =>
                {
                    E::BitwiseNot {
                        value: Box::new(self.operand(op)?),
                        value_type,
                    }
                }
                _ => return Err(unsupported("rvalue")),
            },
            // `-x` is `0 - x`, whose panic check is the subtraction's.
            a::Rvalue::UnaryOp(a::UnOp::Neg(a::OverflowMode::Panic), op) => {
                let value_type = self.adapter.ty(op.ty())?;
                if !value_type.is_signed_integer() {
                    return Err(unsupported("rvalue"));
                }
                let zero = match value_type {
                    Type::I32 => E::Integer { value: 0 },
                    _ => E::SignedInteger {
                        value: 0,
                        value_type: value_type.clone(),
                    },
                };
                E::Binary {
                    operator: "sub".into(),
                    left_type: value_type.clone(),
                    right_type: value_type,
                    left: Box::new(zero),
                    right: Box::new(self.operand(op)?),
                }
            }
            a::Rvalue::UnaryOp(
                a::UnOp::Cast(a::CastKind::Unsize(
                    source,
                    destination,
                    a::UnsizingMetadata::Length(length),
                )),
                op,
            ) => {
                let a::TyKind::Ref(_, array, source_kind) = source.kind() else {
                    return Err(unsupported("array unsize source"));
                };
                let a::TyKind::Array(element, array_length, _) = array.kind() else {
                    return Err(unsupported("array unsize source"));
                };
                let Some(array_length) = array_length.as_usize_literal() else {
                    return Err(unsupported("symbolic array unsize"));
                };
                let mutable = matches!(destination.kind(), a::TyKind::Ref(_, _, a::RefKind::Mut));
                let mismatch = || unsupported("array unsize pointer/length/type mismatch");
                let element = self.adapter.ty(element)?;
                let size = match element {
                    Type::U8 => 1,
                    Type::I32 | Type::U32 => 4,
                    _ => return Err(mismatch()),
                };
                let destination = self.adapter.ty(destination)?;
                if self.adapter.ty(source)? != self.adapter.ty(op.ty())?
                    || destination != self.adapter.ty(ty)?
                    || destination.as_slice_ref() != Some((&element, mutable))
                    || (mutable && element != Type::U8)
                    || (mutable && *source_kind != a::RefKind::Mut)
                    || length.as_usize_literal() != Some(array_length)
                    || array_length > i32::MAX as u128 / size
                {
                    return Err(mismatch());
                }
                E::ArrayToSlice {
                    array: Box::new(self.operand(op)?),
                    mutable,
                }
            }
            // `twice as fn(i32) -> i32`: a crate function item reified as a
            // function pointer.
            a::Rvalue::UnaryOp(a::UnOp::Cast(a::CastKind::FnPtr(..)), a::Operand::Const(c)) => {
                let a::ConstantExprKind::FnDef(pointer) = c.kind() else {
                    return Err(unsupported("function pointer from a non-item"));
                };
                self.function_item_address(pointer, ty)?
            }
            a::Rvalue::UnaryOp(a::UnOp::Cast(a::CastKind::Scalar(..)), op) => E::Cast {
                value: Box::new(self.operand(op)?),
                value_type: self.adapter.ty(ty)?,
            },
            a::Rvalue::BinaryOp(op, l, r) => {
                let left_type = self.adapter.ty(l.ty())?;
                let right_type = self.adapter.ty(r.ty())?;
                // Division, remainder and bitwise operations take two
                // integers of one type, signed or unsigned; Rust panics on a
                // zero divisor and on `MIN / -1`. Narrow signed bitwise
                // results are refused: no proof can yet relate their
                // sign-extended `int` result to the narrow value.
                let same_integer = left_type.is_integer() && left_type == right_type;
                let bitwise = same_integer && !matches!(left_type, Type::I8 | Type::I16);
                let operator = match op {
                    a::BinOp::Add(a::OverflowMode::Panic) => "add",
                    a::BinOp::Sub(a::OverflowMode::Panic) => "sub",
                    a::BinOp::Mul(a::OverflowMode::Panic) => "mul",
                    a::BinOp::Div(a::OverflowMode::Panic) if same_integer => "div",
                    a::BinOp::Rem(a::OverflowMode::Panic) if same_integer => "rem",
                    a::BinOp::Shl(a::OverflowMode::Panic) if left_type.is_integer() => "shl",
                    a::BinOp::Shr(a::OverflowMode::Panic) if left_type.is_integer() => "shr",
                    a::BinOp::BitAnd if bitwise => "bit_and",
                    a::BinOp::BitOr if bitwise => "bit_or",
                    a::BinOp::BitXor if bitwise => "bit_xor",
                    a::BinOp::Eq => "eq",
                    a::BinOp::Ne => "ne",
                    a::BinOp::Lt => "lt",
                    a::BinOp::Le => "le",
                    a::BinOp::Gt => "gt",
                    a::BinOp::Ge => "ge",
                    _ => return Err(unsupported("binary operation or overflow mode")),
                };
                E::Binary {
                    operator: operator.into(),
                    left_type,
                    right_type,
                    left: Box::new(self.operand(l)?),
                    right: Box::new(self.operand(r)?),
                }
            }
            _ => return Err(unsupported("rvalue")),
        })
    }
    fn statement(&self, s: &u::Statement) -> Result<Option<S>, String> {
        if let Some(statement) = self.closure_statement(s)? {
            return Ok(statement);
        }
        if let Some(statement) = self.range_statement(s)? {
            return Ok(Some(statement));
        }
        if let Some(statement) = self.iterator_statement(s)? {
            return Ok(statement);
        }
        match &s.kind {
            // A `match` reads the enum itself; its discriminant local is gone.
            u::StatementKind::Assign(
                a::Place {
                    kind: a::PlaceKind::Local(local),
                    ..
                },
                a::Rvalue::Discriminant(_),
            )
            | u::StatementKind::StorageLive(local)
            | u::StatementKind::StorageDead(local)
                if self.enum_discriminants.contains_key(local) =>
            {
                return Ok(None);
            }
            // `match *r` mentions the referent; a reference's referent is
            // always a valid place, so the mention has no effect.
            u::StatementKind::PlaceMention(a::Place {
                kind: a::PlaceKind::Projection(base, a::ProjectionElem::Deref),
                ..
            }) if base.as_local().is_some() && matches!(base.ty.kind(), a::TyKind::Ref(..)) => {
                return Ok(None);
            }
            _ => {}
        }
        Ok(match &s.kind {
            u::StatementKind::Assign(p, v) => {
                let destination = match v {
                    a::Rvalue::UnaryOp(a::UnOp::Cast(a::CastKind::Transmute(..)), _)
                        if p.as_local().is_some() =>
                    {
                        self.adapter.box_access_type(&p.ty)?
                    }
                    _ => self.adapter.ty(&p.ty)?,
                };
                if destination == Type::Unit {
                    // Only the literal unit value can disappear; never discard a call/read.
                    if !matches!(v, a::Rvalue::Aggregate(a::AggregateKind::Adt(r, None, None), fields)
                        if (r.id == a::TypeDeclId::UNIT || self.adapter.empty_closure_state(r.id))
                            && fields.is_empty())
                    {
                        return Err(unsupported("nonliteral unit assignment"));
                    }
                    return Ok(None);
                }
                if let Type::Record { name } = destination {
                    let a::PlaceKind::Local(target) = p.kind else {
                        return Err(unsupported("partial record assignment"));
                    };
                    match v {
                        a::Rvalue::Aggregate(a::AggregateKind::Adt(r, None, None), fields)
                            if r.id == self.adapter.struct_id(&p.ty)? =>
                        {
                            Some(S::Initialize {
                                target: self.local(target)?,
                                record: name,
                                fields: fields
                                    .iter()
                                    .map(|op| self.operand(op))
                                    .collect::<Result<_, _>>()?,
                            })
                        }
                        a::Rvalue::Use(
                            op @ (a::Operand::Move(source) | a::Operand::Copy(source)),
                            _,
                        ) if self.adapter.ty(&source.ty)? == self.adapter.ty(&p.ty)? => {
                            let a::PlaceKind::Local(source) = source.kind else {
                                let base = self.place(source)?;
                                if !matches!(base, E::EnumField { .. }) {
                                    return Err(unsupported("partial move"));
                                }
                                let id = self.adapter.struct_id(&source.ty)?;
                                let variant = self.adapter.product_constructor(id)?;
                                let fields = (0..self.adapter.fields(id)?.len())
                                    .map(|index| E::EnumField {
                                        name: name.clone(),
                                        base: Box::new(base.clone()),
                                        variant: variant.clone(),
                                        index,
                                    })
                                    .collect();
                                return Ok(Some(S::Initialize {
                                    target: self.local(target)?,
                                    record: name,
                                    fields,
                                }));
                            };
                            if matches!(op, a::Operand::Copy(_)) {
                                if !self.adapter.crate_mode {
                                    return Err(unsupported("record copy outside crate imports"));
                                }
                                Some(S::Copy {
                                    target: self.local(target)?,
                                    source: self.local(source)?,
                                    record: name,
                                })
                            } else {
                                Some(S::Move {
                                    target: self.local(target)?,
                                    source: self.local(source)?,
                                    record: name,
                                })
                            }
                        }
                        _ => return Err(unsupported("record constructor or move")),
                    }
                } else {
                    Some(S::Assign {
                        target: self.place(p)?,
                        value: self.rvalue(v, &p.ty)?,
                    })
                }
            }
            u::StatementKind::StorageDead(id) => Some(S::EndStorage {
                local: self.local(*id)?,
            }),
            u::StatementKind::StorageLive(id)
                if (matches!(self.body.locals.locals[*id].ty.kind(), a::TyKind::Adt(r) if self.adapter.records.contains_key(&r.id) || self.adapter.generic_records.contains_key(&r.id))
                    || matches!(self.body.locals.locals[*id].ty.kind(), a::TyKind::Array(..))
                    || self.spelled.contains(id)) =>
            {
                Some(S::BeginStorage {
                    local: self.local(*id)?,
                })
            }
            u::StatementKind::StorageLive(_)
            | u::StatementKind::Nop
            | u::StatementKind::Borrowck(_) => None,
            _ => return Err(unsupported("statement")),
        })
    }
    /// Whether `block` is the compiler's unreachable fallback of a `match`
    /// that names every variant.
    fn unreachable_block(&self, block: u::BlockId) -> bool {
        self.body.body.get(block).is_some_and(|block| {
            block.statements.iter().all(|statement| {
                matches!(
                    statement.kind,
                    u::StatementKind::StorageLive(_)
                        | u::StatementKind::StorageDead(_)
                        | u::StatementKind::Nop
                )
            }) && matches!(block.terminator.kind, u::TerminatorKind::UndefinedBehavior)
        })
    }
    /// A `match` of crate enum `matched`: one case for each variant a branch
    /// names by its discriminant. The compiler's unreachable fallback of a
    /// `match` that names every variant is dropped; any other fallback is
    /// the case of the variants no branch names.
    fn enum_switch(
        &self,
        matched: &a::Place,
        data: &a::SwitchData,
        branches: &charon_lib::ids::IndexVec<a::BranchId, u::BlockId>,
    ) -> Result<T, String> {
        let (_, variants) = self.adapter.enum_variants(&matched.ty)?;
        let mut cases = Vec::new();
        let mut named = BTreeSet::new();
        for (constant, branch) in &data.branches {
            let variant = match constant.kind() {
                a::ConstantExprKind::Integer(value) => variants
                    .iter()
                    .find(|variant| variant.discriminant == *value),
                a::ConstantExprKind::Discriminant(_, variant) => variants.get(variant.index()),
                _ => None,
            }
            .ok_or_else(|| unsupported("enum switch constant"))?;
            if !named.insert(variant.id) {
                return Err(unsupported("repeated enum switch variant"));
            }
            cases.push(out::SwitchCase {
                label: out::SwitchLabel::Variant {
                    name: variant.name.clone(),
                },
                target: branches[*branch].index(),
            });
        }
        let otherwise = match data.fallback {
            Some(fallback)
                if named.len() == variants.len() && self.unreachable_block(branches[fallback]) =>
            {
                None
            }
            Some(fallback) if named.len() < variants.len() => Some(branches[fallback].index()),
            Some(_) => return Err(unsupported("reachable fallback of an exhaustive match")),
            None if named.len() == variants.len() => None,
            None => return Err(unsupported("enum switch without every variant")),
        };
        Ok(T::Switch {
            scrutinee: self.place(matched)?,
            cases,
            otherwise,
        })
    }
    /// A `match` of an integer with several values: a case for each.
    fn integer_switch(
        &self,
        value: &a::Operand,
        data: &a::SwitchData,
        branches: &charon_lib::ids::IndexVec<a::BranchId, u::BlockId>,
    ) -> Result<T, String> {
        if !self.adapter.ty(value.ty())?.is_integer() {
            return Err(unsupported("multiway switch on a non-integer"));
        }
        let cases = data
            .branches
            .iter()
            .map(|(constant, branch)| {
                Ok(out::SwitchCase {
                    label: out::SwitchLabel::Value {
                        value: self.constant(constant)?,
                    },
                    target: branches[*branch].index(),
                })
            })
            .collect::<Result<_, String>>()?;
        Ok(T::Switch {
            scrutinee: self.operand(value)?,
            cases,
            otherwise: Some(
                branches[data
                    .fallback
                    .ok_or_else(|| unsupported("integer switch without a fallback"))?]
                .index(),
            ),
        })
    }
    /// The drop, at the end of its scope or by `mem::drop`, of a local whose
    /// type `drops_abstractly`: a call of `mem::drop<X>`, which consumes the
    /// value's type resource, `X(w)`.
    fn abstract_drop(&self, ty: &a::Ty, local: a::LocalId, target: usize) -> Result<T, String> {
        let value_type = self.adapter.ty(ty)?;
        let Type::Record { name: record } = &value_type else {
            return Err(unsupported("abstract drop of a non-record"));
        };
        let local = self.local(local)?;
        let function = self
            .adapter
            .owner_library_function(super::standard_library::MEM_DROP, &value_type);
        Ok(T::Call {
            function: function.into(),
            arguments: vec![E::Local {
                name: local.clone(),
            }],
            owned_arguments: vec![out::OwnedArgument {
                index: 0,
                local: Some(local),
                record: record.clone(),
                moved: true,
            }],
            destination: None,
            target,
            result: None,
        })
    }
    fn terminator(&self, t: &u::Terminator) -> Result<T, String> {
        if let Some(terminator) = self.iterator_switch(t)? {
            return Ok(terminator);
        }
        Ok(match &t.kind {
            u::TerminatorKind::Goto { target } => T::Goto {
                target: target.index(),
            },
            u::TerminatorKind::Return => T::Return,
            // Code compiled with `-Cpanic=abort` never unwinds, but the
            // compiler's drop glue keeps its cleanup blocks.
            u::TerminatorKind::UndefinedBehavior
            | u::TerminatorKind::UnwindTerminate
            | u::TerminatorKind::UnwindResume => T::Unreachable,
            u::TerminatorKind::Switch { data, branches } => {
                let a::SwitchScrutinee::Value(value) = &data.scrutinee else {
                    return Err(unsupported("enum switch"));
                };
                if let a::Operand::Move(place) | a::Operand::Copy(place) = value
                    && let a::PlaceKind::Local(local) = place.kind
                    && let Some(matched) = self.enum_discriminants.get(&local)
                {
                    return self.enum_switch(matched, data, branches);
                }
                let [(constant, yes)] = data.branches.as_slice() else {
                    return self.integer_switch(value, data, branches);
                };
                let no = data
                    .fallback
                    .ok_or_else(|| unsupported("exhaustive switch"))?;
                let condition = if let a::ConstantExprKind::Bool(expected) = constant.kind() {
                    if self.adapter.ty(value.ty())? != Type::Bool {
                        return Err(unsupported("boolean switch type mismatch"));
                    }
                    let operand = self.operand(value)?;
                    if *expected {
                        operand
                    } else {
                        E::Not {
                            value: Box::new(operand),
                        }
                    }
                } else {
                    E::Binary {
                        operator: "eq".into(),
                        left_type: self.adapter.ty(value.ty())?,
                        right_type: self.adapter.ty(constant.ty())?,
                        left: Box::new(self.operand(value)?),
                        right: Box::new(self.constant(constant)?),
                    }
                };
                T::If {
                    condition,
                    then_target: branches[*yes].index(),
                    else_target: branches[no].index(),
                }
            }
            // A callable value owns no resource: an `impl Fn` argument is a
            // closure whose captures are scalars.
            u::TerminatorKind::Drop {
                kind: a::DropKind::Precise,
                place,
                target,
                ..
            } if self
                .adapter
                .ty(&place.ty)
                .is_ok_and(|ty| ty.is_function_pointer()) =>
            {
                T::Goto {
                    target: target.index(),
                }
            }
            // A field a recursive generic struct's glue drops, `self.value`
            // of a type parameter's type, and a value of a `Copy` type
            // parameter: the drop does nothing. A recursive struct's
            // derived type resource, which would hold the field's `T(v)`, is
            // not yet given (`design/abstract-types.md`, plan step 5).
            // Elsewhere a drop in place, `*r = x` dropping the old `*r`, is
            // the abstract drop below.
            u::TerminatorKind::Drop {
                kind: a::DropKind::Precise,
                place,
                target,
                ..
            } if matches!(self.adapter.ty(&place.ty), Ok(Type::Parameter { name })
                if (self.drop_glue && place.as_local().is_none())
                    || self.adapter.copy_parameters.borrow().contains(&name)) =>
            {
                T::Goto {
                    target: target.index(),
                }
            }
            // A value of an abstract type parameter: its drop is the
            // abstract drop, the library's `mem::drop<T>`, which consumes
            // what the value owns, `T(x)`, and is the type's drop glue at
            // each instance.
            u::TerminatorKind::Drop {
                kind: a::DropKind::Precise,
                place,
                target,
                ..
            } if matches!(self.adapter.ty(&place.ty), Ok(Type::Parameter { .. })) => {
                let value_type = self.adapter.ty(&place.ty)?;
                let function = self
                    .adapter
                    .owner_library_function(super::standard_library::MEM_DROP, &value_type);
                T::Call {
                    function: function.into(),
                    arguments: vec![self.operand(&a::Operand::Move(place.clone()))?],
                    owned_arguments: Vec::new(),
                    destination: None,
                    target: target.index(),
                    result: None,
                }
            }
            // The same destruction applies to a local, an active variant
            // field and the value a box owns.
            u::TerminatorKind::Drop {
                kind: a::DropKind::Precise,
                place,
                target,
                ..
            } if matches!(
                self.adapter.ty(&place.ty),
                Ok(Type::Box { .. } | Type::Enum { .. } | Type::Collection { .. })
            ) =>
            {
                let a::PlaceKind::Local(local) = place.kind else {
                    return Err(unsupported("partial value drop"));
                };
                T::DropValue {
                    local: self.local(local)?,
                    action: self.adapter.value_drop(&place.ty)?,
                    target: target.index(),
                }
            }
            // A struct with no `Drop` of its own and no glue the import
            // checks, one of whose fields owns something, `Wrap<T>`.
            u::TerminatorKind::Drop {
                kind: a::DropKind::Precise,
                place,
                target,
                ..
            } if self.adapter.drops_abstractly(&place.ty)? => {
                let a::PlaceKind::Local(local) = place.kind else {
                    return Err(unsupported("partial drop"));
                };
                self.abstract_drop(&place.ty, local, target.index())?
            }
            u::TerminatorKind::Drop {
                kind: a::DropKind::Precise,
                place,
                fn_ptr,
                target,
                ..
            } => {
                let id = self.adapter.struct_id(&place.ty)?;
                let glue = self
                    .adapter
                    .krate
                    .fun_decls
                    .get(self.adapter.resolve(fn_ptr)?)
                    .ok_or_else(|| unsupported("missing drop glue"))?;
                // Named flat-record drop interpretation: scalar/reference fields need no
                // field cleanup; rustc-generated Destruct glue calls the imported Drop method.
                let a::FunSource::TraitImpl {
                    trait_ref,
                    impl_ref,
                    ..
                } = &glue.src
                else {
                    return Err(unsupported("non-generated drop glue"));
                };
                let tr = self
                    .adapter
                    .krate
                    .trait_decls
                    .get(trait_ref.id)
                    .ok_or_else(|| unsupported("missing Destruct trait"))?;
                let imp = self
                    .adapter
                    .krate
                    .trait_impls
                    .get(impl_ref.id)
                    .ok_or_else(|| unsupported("missing Destruct impl"))?;
                if tr.item_meta.lang_item != Some(LangItem::Destruct)
                    || !matches!(imp.src, a::TraitImplSource::Destruct)
                    || imp
                        .impl_trait
                        .generics
                        .types
                        .first()
                        .and_then(|t| self.adapter.struct_id(t).ok())
                        != Some(id)
                {
                    return Err(unsupported("drop glue/type mismatch"));
                }
                let a::PlaceKind::Local(local) = place.kind else {
                    return Err(unsupported("partial drop"));
                };
                // An instance of a generic struct's glue is declared where a
                // drop names it.
                self.adapter.drop_glue_of(&place.ty)?;
                let Type::Record { name: record } = self.adapter.ty(&place.ty)? else {
                    return Err(unsupported("drop of a non-record"));
                };
                T::Drop {
                    local: self.local(local)?,
                    record,
                    target: target.index(),
                }
            }
            u::TerminatorKind::Call { call, target, .. } => {
                let ptr = match &call.func {
                    a::FnOperand::Regular(ptr) if self.adapter.is_dyn_fn_call(ptr) => {
                        return self.dyn_fn_call(call, *target);
                    }
                    a::FnOperand::Regular(ptr) => {
                        if let Some(interface) = self.adapter.interface_call(ptr)? {
                            return self.interface_method_call(interface, call, *target);
                        }
                        ptr
                    }
                    a::FnOperand::Dynamic(pointer) => {
                        if let Some(interface) = self.adapter.vtable_call(pointer)? {
                            return self.interface_method_call(interface, call, *target);
                        }
                        return self.pointer_call(pointer, call, *target);
                    }
                };
                // `<Box as Drop>::drop(b)` of a box whose contents were moved
                // out frees the allocation alone.
                if self.adapter.box_drop_call(call)? {
                    let [a::Operand::Move(boxed)] = call.args.as_slice() else {
                        return Err(unsupported("`Box` drop operand"));
                    };
                    let (a::PlaceKind::Local(local), Type::Box { pointee }) =
                        (&boxed.kind, self.adapter.ty(&boxed.ty)?)
                    else {
                        return Err(unsupported("`Box` drop operand"));
                    };
                    self.adapter
                        .owner_library_function(super::standard_library::BOX_DROP, &pointee);
                    return Ok(T::DropValue {
                        local: self.local(*local)?,
                        action: out::ValueDrop::Box {
                            record: boxed_type_name(&pointee),
                            value_type: Type::Box { pointee },
                            contents: Box::default(),
                        },
                        target: target.index(),
                    });
                }
                let id = self.adapter.resolve(ptr)?;
                let callee = self
                    .adapter
                    .krate
                    .fun_decls
                    .get(id)
                    .ok_or_else(|| unsupported("missing call definition"))?;
                // `Box::new(value)` of a record moves it into a new allocation.
                if callee.item_meta.diagnostic_item.as_deref() == Some("box_new") {
                    let [operand] = call.args.as_slice() else {
                        return Err(unsupported("Box::new operand"));
                    };
                    let a::PlaceKind::Local(destination) = &call.dest.kind else {
                        return Err(unsupported("projected Box::new destination"));
                    };
                    let pointee = match self.adapter.ty(&call.dest.ty)? {
                        Type::Box { pointee } => *pointee,
                        _ => return Err(unsupported("Box::new destination type")),
                    };
                    // The library's `Box::new<T>`, whose contract is the box.
                    let function = self
                        .adapter
                        .owner_library_function(super::standard_library::BOX_NEW, &pointee);
                    // A struct moves into the box from its local; a scalar is
                    // a value, `Box::new(0u32)`.
                    let (argument, owned_arguments) = match (&pointee, operand) {
                        (Type::Record { name }, a::Operand::Move(source)) => {
                            let a::PlaceKind::Local(source_local) = &source.kind else {
                                return Err(unsupported("projected Box::new operand"));
                            };
                            let source_local = self.local(*source_local)?;
                            (
                                E::Local {
                                    name: source_local.clone(),
                                },
                                vec![out::OwnedArgument {
                                    index: 0,
                                    local: Some(source_local),
                                    record: name.clone(),
                                    moved: true,
                                }],
                            )
                        }
                        (scalar, operand) if scalar.is_scalar() => {
                            (self.operand(operand)?, Vec::new())
                        }
                        // A value of a type parameter moves into the box, and
                        // so does a box, the address of its own allocation.
                        (
                            Type::Parameter { .. } | Type::Box { .. },
                            operand @ a::Operand::Move(_),
                        ) => (self.operand(operand)?, Vec::new()),
                        _ => {
                            return Err(unsupported(
                                "Box::new of a value that is not a struct or a scalar",
                            ));
                        }
                    };
                    return Ok(T::Call {
                        function: function.into(),
                        arguments: vec![argument],
                        owned_arguments,
                        destination: Some(self.local(*destination)?),
                        target: target.index(),
                        result: None,
                    });
                }
                if let Some(method) = self.adapter.str_index(callee, ptr, call)? {
                    let a::PlaceKind::Local(destination) = call.dest.kind else {
                        return Err(unsupported("projected string index destination"));
                    };
                    let range =
                        self.local(protocol::local(protocol::operand_place(&call.args[1])?)?)?;
                    let mut arguments = vec![self.operand(&call.args[0])?];

                    // Rust evaluates the range before the call. Pass just
                    // the fields present in its particular range type.
                    if matches!(method, "index" | "index_from" | "index_inclusive") {
                        arguments.push(E::RangeBound {
                            range: range.clone(),
                            end: false,
                        });
                    }
                    if matches!(
                        method,
                        "index" | "index_to" | "index_inclusive" | "index_to_inclusive"
                    ) {
                        arguments.push(E::RangeBound { range, end: true });
                    }
                    let function = self.adapter.adapted_str_method(
                        callee,
                        method,
                        arguments.len(),
                        Type::str_ref(),
                    )?;
                    return Ok(T::Call {
                        function: function.into(),
                        arguments,
                        owned_arguments: Vec::new(),
                        destination: Some(self.local(destination)?),
                        target: target.index(),
                        result: None,
                    });
                }
                // A Rust core method the library specifies calls its
                // external function, whose contract is the library's.
                for recognize in [
                    Adapter::core_method_call,
                    Adapter::unwrap_method_call,
                    Adapter::slice_method_call,
                    Adapter::str_method_call,
                    Adapter::slice_split_at_call,
                    Adapter::option_take_method_call,
                    Adapter::mem_swap_call,
                    Adapter::indexed_method_call,
                    Adapter::optional_slice_method,
                    Adapter::borrowed_method_call,
                ] {
                    let Some(function) = recognize(self.adapter, callee, ptr, call)? else {
                        continue;
                    };
                    let a::PlaceKind::Local(destination) = call.dest.kind else {
                        return Err(unsupported("projected call destination"));
                    };
                    // `expect`'s message is not passed on.
                    let core_methods = self.adapter.core_methods.borrow();
                    let parameters = &core_methods[&function].parameters;
                    let arguments = call
                        .args
                        .iter()
                        .zip(parameters)
                        .map(|(arg, parameter)| {
                            let value = self.operand(arg)?;
                            // A shared reference to a shared slice supplies the
                            // slice value to a by-value parameter. Temporary
                            // folding cancels the compiler's matching auto-borrow.
                            if parameter.value_type.is_str_ref()
                                && str_methods::shared_str_reference(arg.ty())
                            {
                                return Ok(E::Deref {
                                    reference: Box::new(value),
                                    value_type: Type::str_ref(),
                                });
                            }
                            Ok(value)
                        })
                        .collect::<Result<_, String>>()?;
                    return Ok(T::Call {
                        function: function.into(),
                        arguments,
                        owned_arguments: Vec::new(),
                        destination: Some(self.local(destination)?),
                        target: target.index(),
                        result: None,
                    });
                }
                self.adapter.assignment_operator_call(callee, ptr, call)?;
                self.adapter.default_constructor_call(callee, ptr, call)?;
                if callee.item_meta.diagnostic_item.as_deref() == Some("mem_drop") {
                    let [a::Operand::Move(p)] = call.args.as_slice() else {
                        return Err(unsupported("mem::drop operand"));
                    };
                    let a::PlaceKind::Local(local) = p.kind else {
                        return Err(unsupported("partial explicit drop"));
                    };
                    // Explicit drop moves the value into exactly the same
                    // destruction as ending its scope. Check the identity
                    // and signature before interpreting the call that way.
                    // A move can reborrow a record at a distinct region
                    // id. Compare the imported types after region erasure.
                    let dropped_type = self.adapter.ty(&p.ty)?;
                    if callee.item_meta.is_local
                        || !protocol::path(&callee.item_meta.name, &["core", "mem", "drop"])
                        || !protocol::safe_rust_call(callee, call)
                        || !matches!(callee.src, a::FunSource::Normal)
                        || callee.generics.types.len() != 1
                        || !callee.generics.const_generics.is_empty()
                        || !ptr.generics.const_generics.is_empty()
                        || !matches!(ptr.generics.types.as_raw_slice(), [ty] if self.adapter.ty(ty)? == dropped_type)
                        || !matches!(callee.signature.inputs.as_slice(), [ty] if protocol::variable(ty))
                        || self.adapter.ty(&callee.signature.output)? != Type::Unit
                        || self.adapter.ty(&call.dest.ty)? != Type::Unit
                    {
                        return Err(unsupported("mem::drop signature"));
                    }
                    if matches!(
                        dropped_type,
                        Type::Borrowed { .. }
                            | Type::Box { .. }
                            | Type::Enum { .. }
                            | Type::Parameter { .. }
                            | Type::Collection { .. }
                    ) {
                        return Ok(T::DropValue {
                            local: self.local(local)?,
                            action: self.adapter.value_drop(&p.ty)?,
                            target: target.index(),
                        });
                    }
                    if self.adapter.drops_abstractly(&p.ty)? {
                        return self.abstract_drop(&p.ty, local, target.index());
                    }
                    let record = self.adapter.record_id(&p.ty)?;
                    T::Drop {
                        local: self.local(local)?,
                        record: self.adapter.records[&record].clone(),
                        target: target.index(),
                    }
                } else {
                    // The callee's `impl Fn` parameters take their callable
                    // types from its own bounds; a closure argument's type is
                    // compared with them.
                    let callee_parameters =
                        self.adapter.callable_type_parameters(&callee.generics)?;
                    // Use the same instantiation for types and destruction.
                    let instantiation = self.adapter.call_instantiation(&callee_parameters, ptr)?;
                    let (callee_inputs, callee_output) = match &instantiation {
                        Some(instance) => {
                            self.adapter.signature_types_at(callee, &instance.types)?
                        }
                        None => (
                            self.adapter.callee_signature_types(callee)?,
                            if self.adapter.crate_mode {
                                self.adapter.ty(&callee.signature.output)?
                            } else {
                                Type::Unit
                            },
                        ),
                    };
                    if self.adapter.crate_mode
                        && (call.args.len() != callee_inputs.len()
                            || self.adapter.ty(&call.dest.ty)? != callee_output)
                    {
                        return Err(unsupported("source call signature/destination type"));
                    }
                    if self.adapter.crate_mode {
                        for (arg, ty) in call.args.iter().zip(&callee_inputs) {
                            let argument = self.adapter.ty(arg.ty())?;
                            // A reference to a crate struct is passed for a
                            // reference to a crate trait's type parameter.
                            let trait_object = matches!(
                                (ty, &argument),
                                (
                                    Type::Reference { mutable, pointee },
                                    Type::Reference { mutable: passed, pointee: value },
                                ) if **pointee == Type::TraitObject
                                    && mutable == passed
                                    && matches!(**value, Type::Record { .. } | Type::TraitObject)
                            );
                            if argument != *ty && !trait_object {
                                return Err(unsupported("source call operand type"));
                            }
                        }
                    }
                    if call.safety == a::CallSafety::Unsafe
                        || callee.signature.is_unsafe
                        || ptr.generics.types.len() != callee_parameters.len()
                        || !ptr.generics.types.iter().zip(&callee_parameters).all(
                            |(ty, parameter)| match ty.kind() {
                                a::TyKind::Adt(r) if self.adapter.closure_state(r.id) => true,
                                a::TyKind::FnDef(_) => true,
                                // A crate trait's type parameter is reached
                                // only through the trait.
                                _ if *parameter == Some(Type::TraitObject) => true,
                                // An abstract type parameter is instantiated.
                                _ => {
                                    matches!(parameter, Some(Type::Parameter { .. }))
                                        && instantiation.is_some()
                                }
                            },
                        )
                    {
                        return Err(unsupported("unsafe or generic call"));
                    }
                    let a::PlaceKind::Local(dest) = call.dest.kind else {
                        return Err(unsupported("projected call destination"));
                    };
                    let mut owned_arguments = Vec::new();
                    let arguments: Vec<E> = call
                        .args
                        .iter()
                        .enumerate()
                        .map(|(index, op)| {
                            if let Type::Record { name } = self.adapter.ty(op.ty())? {
                                if !self.adapter.crate_mode {
                                    return Err(unsupported(
                                        "owned call operand outside crate imports",
                                    ));
                                }
                                let (a::Operand::Move(place) | a::Operand::Copy(place)) = op else {
                                    return Err(unsupported("owned constant call operand"));
                                };
                                let a::PlaceKind::Local(local) = place.kind else {
                                    return Err(unsupported("projected owned call operand"));
                                };
                                let local = self.local(local)?;
                                owned_arguments.push(out::OwnedArgument {
                                    index,
                                    local: Some(local.clone()),
                                    record: name,
                                    moved: matches!(op, a::Operand::Move(_)),
                                });
                                Ok(E::Local { name: local })
                            } else {
                                self.operand(op)
                            }
                        })
                        .collect::<Result<_, String>>()?;
                    // A crate struct reference passed as a crate trait's
                    // object becomes the object for the call.
                    for (index, operand) in call.args.iter().enumerate() {
                        let generic = callee
                            .signature
                            .inputs
                            .get(index)
                            .and_then(|ty| self.adapter.object_parameter_trait(callee, ty))
                            .and_then(|trait_id| match operand.ty().kind() {
                                a::TyKind::Ref(_, pointee, kind) => {
                                    self.adapter.object_record(pointee).map(|record| {
                                        (record, trait_id, matches!(kind, a::RefKind::Shared))
                                    })
                                }
                                _ => None,
                            });
                        let unsized_object = match operand {
                            a::Operand::Move(place) | a::Operand::Copy(place) => match place.kind {
                                a::PlaceKind::Local(local) => {
                                    self.unsized_objects.get(&local).cloned()
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some((record, (_, trait_name), shared)) = generic.or(unsized_object)
                        {
                            let binding = crate::kernel::RustBindingContract {
                                conversion: crate::kernel::RustObjectConversion {
                                    record,
                                    trait_name,
                                },
                                kind: crate::kernel::ReferenceBindingKind::acquire(shared),
                            };
                            self.coercions.borrow_mut().push(traits::ObjectCoercion {
                                argument: index,
                                binding,
                                value: arguments[index].clone(),
                            });
                        }
                    }
                    let function = match instantiation {
                        Some(instance) => {
                            let name =
                                self.adapter.generic_instance(id, callee, &instance.types)?;
                            instance.request(self, &name, id, call, t.span);
                            name
                        }
                        None => self
                            .adapter
                            .functions
                            .get(&id)
                            .ok_or_else(|| self.adapter.unmodeled_call(callee))?
                            .clone(),
                    };
                    T::Call {
                        function: function.into(),
                        arguments,
                        owned_arguments,
                        destination: Some(self.local(dest)?),
                        target: target.index(),
                        result: None,
                    }
                }
            }
            _ => return Err(unsupported("terminator (including unreconstructed checks)")),
        })
    }
}

#[cfg(any(test, feature = "test-support"))]
pub fn decode(bytes: &[u8], source: &str, source_bytes: &[u8]) -> Result<out::RustExport, String> {
    decode_crate(bytes, source, source_bytes, None, None)
}

#[cfg(any(test, feature = "test-support"))]
pub fn decode_crate(
    bytes: &[u8],
    source: &str,
    source_bytes: &[u8],
    crate_config: Option<&super::crate_inputs::CrateConfig>,
    sources: Option<&super::crate_inputs::SourceFiles>,
) -> Result<out::RustExport, String> {
    decode_with_interfaces(
        bytes,
        source,
        source_bytes,
        crate_config,
        sources,
        &BTreeSet::new(),
    )
}

pub(super) fn decode_with_interfaces(
    bytes: &[u8],
    source: &str,
    source_bytes: &[u8],
    crate_config: Option<&super::crate_inputs::CrateConfig>,
    sources: Option<&super::crate_inputs::SourceFiles>,
    interfaces: &BTreeSet<String>,
) -> Result<out::RustExport, String> {
    let artifact: ExtractionArtifact =
        serde_json::from_slice(bytes).map_err(|e| format!("Charon artifact: {e}"))?;
    if artifact.extractor_revision != profile::get().extractor_revision
        || artifact.compiler_commit != profile::get().compiler_commit
        || artifact.profile != profile::get().extraction
        || artifact.flags
            != crate_config.map_or_else(|| profile::get().flags.clone(), |c| c.flags())
        || artifact.crate_config.as_ref() != crate_config
        || artifact.crate_profile.as_deref()
            != crate_config.map(|_| super::crate_inputs::PROFILE_ID)
    {
        return Err("Charon artifact differs from the locked compiler profile".into());
    }
    match sources {
        Some(files) => super::symbols::check_files(files)?,
        None => super::symbols::check([(source, source_bytes)].into_iter())?,
    }
    let instance_layouts = artifact.instance_layouts;
    let instance_offsets = artifact.instance_offsets;
    let data = artifact.data;
    if data.has_errors {
        return Err("Charon partial artifact rejected".into());
    }
    let mut krate = data.translated;
    let opts = &krate.options;
    let mut expected = charon_lib::options::CliOpts {
        ullbc: true,
        mir: Some(charon_lib::options::MirLevel::Optimized),
        precise_drops: true,
        reconstruct_fallible_operations: true,
        sysroot: Some("default".into()),
        opaque: vec!["core".into(), "alloc".into(), "std".into()],
        error_on_warnings: true,
        dest_file: opts.dest_file.clone(),
        start_from: crate_config.map_or_else(Vec::new, |c| c.roots.clone()),
        ..Default::default()
    };
    // The driver clears rustc_args after consuming them; the refresh-owned
    // envelope records those flags along with the checked compiler identity.
    let cargo = match (crate_config, sources) {
        (Some(c), Some(files)) => super::cargo::plan(c, source, files)?,
        _ => super::cargo::Plan::default(),
    };
    expected
        .opaque
        .extend(cargo.libraries.iter().map(|lib| lib.name.clone()));
    expected.opaque.extend(cargo.registry.iter().cloned());
    // A full capture can also serve a caller that assumes some bodies.
    if opts.opaque != expected.opaque {
        expected
            .opaque
            .extend(opaque_paths(crate_config, interfaces));
    }
    if opts != &expected {
        return Err("Rust artifact differs from the pinned extraction profile".into());
    }
    if let Some(c) = crate_config {
        if krate.crate_name != c.name {
            return Err("Charon crate identity differs from configuration".into());
        }
        let sources = sources.ok_or("missing locked crate sources")?;
        let mut seen = BTreeSet::new();
        for file in &krate.files {
            if let a::FileName::Local(path) = &file.name {
                if path.is_absolute() {
                    continue;
                }
                let name = path.to_str().ok_or("Charon source path is not UTF-8")?;
                // Charon leaves external source text out of the artifact.
                // Its bytes are already pinned by the crate source lock.
                let opaque = cargo.has_library(&file.crate_name) && file.contents.is_none();
                if !seen.insert(name)
                    || !sources.contains_key(name)
                    || (!opaque
                        && sources.get(name).map(Vec::as_slice)
                            != file.contents.as_deref().map(str::as_bytes))
                {
                    return Err(format!(
                        "Charon file `{}` differs from locked crate source closure",
                        name.chars().take(120).collect::<String>()
                    ));
                }
            }
        }
        // External source locations may also be Local (e.g. /rustc/library).
        // Ownership comes from declarations, never the crate-name spelling.
        let metadata = krate
            .type_decls
            .iter()
            .map(|d| &d.item_meta)
            .chain(krate.fun_decls.iter().map(|d| &d.item_meta))
            .chain(krate.global_decls.iter().map(|d| &d.item_meta))
            .chain(krate.trait_decls.iter().map(|d| &d.item_meta))
            .chain(krate.trait_impls.iter().map(|d| &d.item_meta));
        for meta in metadata.filter(|m| m.is_local) {
            let file = krate
                .files
                .get(meta.span.data().file_id)
                .ok_or("missing local declaration source")?;
            let a::FileName::Local(path) = &file.name else {
                return Err("local declaration is outside locked crate sources".into());
            };
            if !path.to_str().is_some_and(|name| seen.contains(name)) {
                return Err("local declaration is outside locked crate sources".into());
            }
        }
        if !seen.contains(source) {
            return Err("Charon artifact is missing the crate root".into());
        }
    } else {
        let files: Vec<_> = krate
            .files
            .iter()
            .filter(|f| f.crate_name == krate.crate_name)
            .collect();
        if files.len() != 1 || files[0].contents.as_deref().map(str::as_bytes) != Some(source_bytes)
        {
            return Err("Rust single-file import requires exactly one locked source file".into());
        }
    }
    closures::scope_parameters(&mut krate);
    let mut adapter = Adapter {
        scalar_iteration: false,
        cargo: &cargo,
        crate_mode: crate_config.is_some(),
        krate: &krate,
        records: BTreeMap::new(),
        enums: BTreeMap::new(),
        functions: BTreeMap::new(),
        destructors: BTreeMap::new(),
        drop_types: drop_types::DropTypes::of(&krate),
        drop_glues: BTreeMap::new(),
        closure_shims: BTreeMap::new(),
        closure_declarations: krate
            .type_decls
            .iter()
            .filter(|decl| {
                decl.item_meta.is_local && matches!(decl.src, a::TypeSource::Closure { .. })
            })
            .map(|decl| (decl.item_meta.name.name.clone(), decl.item_meta.span))
            .collect(),
        closure_sources: std::cell::RefCell::default(),
        closure_calls: BTreeMap::new(),
        user_iterator_nexts: BTreeSet::new(),
        closure_captures: BTreeMap::new(),
        callable_parameters: std::cell::RefCell::default(),
        parameter_spellings: std::cell::RefCell::default(),
        copy_parameters: std::cell::RefCell::new(BTreeSet::new()),
        trait_impl_methods: BTreeMap::new(),
        trait_instances: std::cell::RefCell::default(),
        generic_instances: std::cell::RefCell::default(),
        drop_requests: std::cell::RefCell::default(),
        instance_types: std::cell::RefCell::default(),
        generic_records: BTreeMap::new(),
        record_instances: std::cell::RefCell::default(),
        enum_instances: std::cell::RefCell::default(),
        value_glue: std::cell::RefCell::default(),
        core_methods: std::cell::RefCell::default(),
        instance_layouts: &instance_layouts,
        instance_offsets: instance_offsets.as_ref(),
        record_layouts: std::cell::RefCell::default(),
        value_layouts: std::cell::RefCell::default(),
    };
    if crate_config.is_some() {
        adapter.record_closure_captures()?;
    }
    let mut enums = Vec::new();
    for (id, record) in krate.type_decls.iter_indexed() {
        if !record.item_meta.is_local
            && protocol::path(
                &record.item_meta.name,
                &["core", "num", "error", "ParseIntError"],
            )
        {
            let error = super::standard_library::concrete::parse_int_error();
            adapter.enums.insert(id, error.name.clone());
            enums.push(error);
        }
        if record.item_meta.is_local {
            let context = |error: String| {
                if let Some(method) = derived_method(&krate, &record.item_meta.name) {
                    let span = record.item_meta.span;
                    format!(
                        "{} {method}: {error}",
                        refusal_location(&krate, source, span, span)
                    )
                } else {
                    error
                }
            };
            let refuse = |what| context(unsupported(what));
            // A closure's state is not a record: its captures become the
            // closure's leading parameters.
            if let a::TypeSource::Closure { .. } = &record.src {
                if !record.generics.types.is_empty() {
                    return Err(refuse("generic closure"));
                }
                continue;
            }
            // A crate trait's vtable is not a record either: a call through
            // it is a call of the trait's interface function.
            if let a::TypeSource::VTable { .. } = &record.src {
                continue;
            }
            // An enum is a value the sidecar names as a `spec enum`.
            if let a::TypeDeclKind::Enum(_) = &record.kind {
                if !record.generics.const_generics.is_empty()
                    || !record.generics.regions.is_empty()
                    || !matches!(record.src, a::TypeSource::Normal)
                {
                    return Err(refuse(
                        "enum with const or lifetime parameters or generated source",
                    ));
                }
                if !record.generics.types.is_empty()
                    && adapter
                        .parameters_bound_by(&record.generics, LangItem::Sized)
                        .len()
                        != record.generics.types.len()
                {
                    return Err(context(closures::unsized_parameter()));
                }
                let name = if crate_config.is_some() {
                    qualified_item_name(&record.item_meta.name, &krate.crate_name)
                        .map_err(|_| refuse("nested or generated enum in a crate unit"))?
                } else {
                    simple_name(&record.item_meta.name, &krate.crate_name)?
                };
                adapter.enums.insert(id, name);
                continue;
            }
            if !record.generics.types.is_empty()
                && record.generics.const_generics.is_empty()
                && record.generics.trait_clauses.iter().all(|clause| {
                    krate
                        .trait_decls
                        .get(clause.trait_.skip_binder.id)
                        .and_then(|decl| decl.item_meta.lang_item.clone())
                        .is_some_and(|item| {
                            matches!(
                                item,
                                LangItem::Sized
                                    | LangItem::MetaSized
                                    | LangItem::Destruct
                                    | LangItem::Copy
                                    | LangItem::Clone
                            )
                        })
                })
                && matches!(record.src, a::TypeSource::Normal)
                && crate_config.is_some()
            {
                let sized = adapter.parameters_bound_by(&record.generics, LangItem::Sized);
                if sized.len() != record.generics.types.len() {
                    return Err(context(closures::unsized_parameter()));
                }
                adapter.generic_records.insert(
                    id,
                    qualified_item_name(&record.item_meta.name, &krate.crate_name)
                        .map_err(context)?,
                );
                continue;
            }
            if !record.generics.types.is_empty()
                || !record.generics.const_generics.is_empty()
                || !matches!(record.src, a::TypeSource::Normal)
            {
                return Err(refuse("generic or generated source record"));
            }
            adapter.records.insert(
                id,
                if crate_config.is_some() {
                    qualified_item_name(&record.item_meta.name, &krate.crate_name)
                        .map_err(context)?
                } else {
                    simple_name(&record.item_meta.name, &krate.crate_name)?
                },
            );
        }
    }
    // A refusal while naming or checking an item names where it is.
    let mut item_location = format!("{source}:1");
    let mut constant_initializers = BTreeSet::new();
    (|| -> Result<(), String> {
        for (id, f) in krate.fun_decls.iter_indexed() {
            if !f.item_meta.is_local {
                item_location = format!("{source}:1");
                if let Some(name) = dependency_function(&krate, f, &cargo, interfaces)? {
                    adapter.functions.insert(id, name);
                }
                continue;
            }
            item_location = refusal_location(&krate, source, f.item_meta.span, f.item_meta.span);
            if let Some(context) = derived_method(&krate, &f.item_meta.name) {
                item_location.push(' ');
                item_location.push_str(&context);
            }
            let name = match &f.src {
                a::FunSource::Normal
                    if crate_config.is_some() && adapter.closure_as_fn_name(f)?.is_some() =>
                {
                    let closure = adapter.closure_as_fn_name(f)?.unwrap();
                    adapter.closure_shims.insert(id, closure);
                    continue;
                }
                a::FunSource::Normal => {
                    if crate_config.is_some() {
                        adapter.qualified_function_name(&f.item_meta.name)?
                    } else {
                        simple_name(&f.item_meta.name, &krate.crate_name)?
                    }
                }
                // A crate trait method's implementation, which a call through
                // the trait reaches by the trait's interface function.
                a::FunSource::TraitImpl {
                    trait_ref,
                    impl_ref,
                    item_id,
                    ..
                } if adapter.interface_trait(trait_ref.id)? => {
                    let (name, interface) =
                        adapter.trait_impl_method(f, impl_ref.id, trait_ref.id, *item_id)?;
                    adapter.trait_impl_methods.insert(id, interface);
                    name
                }
                // A crate trait's default method: its body is the trait's
                // interface function for that method, generic over the
                // implementing type, verified once against the interface.
                a::FunSource::TraitDefault {
                    trait_ref, item_id, ..
                } if adapter.interface_trait(trait_ref.id)? => {
                    adapter.interface_name(trait_ref.id, *item_id, &trait_ref.generics)?
                }
                a::FunSource::TraitImpl {
                    trait_ref,
                    impl_ref,
                    ..
                } => {
                    let tr = krate
                        .trait_decls
                        .get(trait_ref.id)
                        .ok_or_else(|| unsupported("missing trait"))?;
                    if tr.item_meta.lang_item == Some(LangItem::Destruct) {
                        // A struct holding a box drops it in its glue, which frees
                        // the box's contents through their own glue: a recursive
                        // function, checked against its sidecar contract.
                        let imp = krate
                            .trait_impls
                            .get(impl_ref.id)
                            .ok_or_else(|| unsupported("missing Destruct impl"))?;
                        let Some((rec, record)) = imp
                            .impl_trait
                            .generics
                            .types
                            .first()
                            .and_then(|ty| adapter.struct_id(ty).ok().map(|rec| (rec, ty)))
                        else {
                            continue;
                        };
                        if !adapter.record_holds_box(rec)? {
                            continue;
                        }
                        // A generic struct's glue is generic over its parameters,
                        // named at the struct's instance at them.
                        let record = adapter.with_callable_parameters(
                            adapter.callable_type_parameters(&f.generics)?,
                            || adapter.ty(record),
                        )?;
                        let Type::Record { name } = record else {
                            return Err(unsupported("drop glue of a non-record"));
                        };
                        let target = RustDestructor::Glue(name);
                        adapter.functions.insert(id, target.contract_name());
                        adapter.drop_glues.insert(rec, id);
                        continue;
                    }
                    // A closure's `Fn::call` is the closure; its `FnMut` and
                    // `FnOnce` methods only forward to it.
                    if matches!(
                        tr.item_meta.lang_item,
                        Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce)
                    ) {
                        let imp = krate
                            .trait_impls
                            .get(impl_ref.id)
                            .ok_or_else(|| unsupported("missing Fn impl"))?;
                        // A function item's `Fn` methods forward to the item,
                        // which an `impl Fn` argument names directly.
                        if matches!(
                            imp.impl_trait.generics.types.first().map(|ty| ty.kind()),
                            Some(a::TyKind::FnDef(_))
                        ) {
                            continue;
                        }
                        let (closure, state) = adapter.closure_impl_path(imp).ok_or_else(|| {
                            unsupported("Fn trait implementation outside a closure")
                        })?;
                        if crate_config.is_none() {
                            return Err(unsupported("closure outside crate imports"));
                        }
                        if tr.item_meta.lang_item != Some(LangItem::Fn) {
                            continue;
                        }
                        adapter.closure_calls.insert(id, state);
                        let name = adapter.closure_name(closure, f.item_meta.span)?;
                        adapter.functions.insert(id, name);
                        continue;
                    }
                    // A derived `clone` of a `Copy` type is the bitwise copy
                    // Click makes of every `Copy` value; a `Copy` bound
                    // reaches it as the supertrait's method, never a call.
                    if tr.item_meta.lang_item == Some(LangItem::Clone)
                        && krate
                            .trait_impls
                            .get(impl_ref.id)
                            .is_some_and(automatically_derived)
                    {
                        continue;
                    }
                    if tr.item_meta.lang_item != Some(LangItem::Drop) {
                        let name = if adapter.is_default_method(f) {
                            adapter.default_constructor_name(f)?
                        } else if Adapter::is_core_iterator(tr) {
                            let name = adapter.user_iterator_next_name(f)?;
                            adapter.user_iterator_nexts.insert(name.clone());
                            name
                        } else {
                            adapter.assignment_operator_name(f)?
                        };
                        adapter.functions.insert(id, name);
                        continue;
                    }
                    let imp = krate
                        .trait_impls
                        .get(impl_ref.id)
                        .ok_or_else(|| unsupported("missing Drop impl"))?;
                    let receiver = imp
                        .impl_trait
                        .generics
                        .types
                        .first()
                        .ok_or_else(|| unsupported("missing Drop receiver"))?;
                    let (rec, name) = match receiver.kind() {
                        a::TyKind::Adt(r) if adapter.enums.contains_key(&r.id) => {
                            let ty = adapter.with_callable_parameters(
                                adapter.callable_type_parameters(&f.generics)?,
                                || adapter.ty(receiver),
                            )?;
                            let Type::Enum { name } = ty else {
                                return Err(unsupported("non-enum Drop receiver"));
                            };
                            (r.id, name)
                        }
                        _ => {
                            let rec = adapter.record_id(receiver)?;
                            (rec, adapter.records[&rec].clone())
                        }
                    };
                    if adapter.destructors.insert(rec, id).is_some() {
                        return Err(unsupported("duplicate destructor"));
                    }
                    RustDestructor::Drop(name).contract_name()
                }
                // A `dyn Fn` value's vtable and its shims carry no behavior the
                // importer reads: a call through the value is checked against a
                // contract of the value, not the vtable's entries.
                a::FunSource::GlobalInitializer(reference)
                    if krate.global_decls.get(reference.id).is_some_and(|global| {
                        matches!(global.src, a::GlobalSource::VTableInstance { .. })
                    }) =>
                {
                    continue;
                }
                a::FunSource::VTableShim => continue,
                a::FunSource::GlobalInitializer(reference) => {
                    let name = adapter.constant_initializer_name(id, f, reference)?;
                    constant_initializers.insert(name.clone());
                    name
                }
                _ => return Err(unsupported("function source")),
            };
            let located = |error: String| {
                format!(
                    "{} in {name}: {error}",
                    refusal_location(&krate, source, f.item_meta.span, f.item_meta.span)
                )
            };
            if !adapter.crate_mode
                && matches!(adapter.ty(&f.signature.output)?, Type::Record { .. })
            {
                return Err(located(
                    "Rust reference/aggregate returns are not supported".into(),
                ));
            }
            // A `safe fn` in an `unsafe extern "C"` block is a declaration
            // without a body, whose calls a sidecar `extern fn` contract states.
            let abi = if matches!(f.body, a::Body::Extern(_)) {
                a::Abi::C
            } else {
                a::Abi::Rust
            };
            if f.signature.is_unsafe
                || f.signature.abi != abi
                || f.signature.is_variadic
                || (!f.generics.types.is_empty()
                    && (crate_config.is_none()
                        || adapter
                            .callable_type_parameters(&f.generics)?
                            .iter()
                            .any(Option::is_none)))
                || !f.generics.const_generics.is_empty()
            {
                return Err(unsupported("unsafe, foreign, or generic function"));
            }
            adapter.functions.insert(id, name);
        }
        Ok(())
    })()
    .map_err(|error| {
        if error.starts_with(&format!("{item_location}:"))
            || error.starts_with(&format!("{item_location} in "))
        {
            error
        } else {
            format!("{item_location}: {error}")
        }
    })?;
    // A `Drop` implementation runs before the glue drops the fields; a
    // struct with both is later work.
    if adapter
        .drop_glues
        .keys()
        .any(|id| adapter.destructors.contains_key(id))
    {
        return Err(unsupported("destructor of a struct holding a box"));
    }
    for id in adapter.destructors.keys() {
        if adapter.enums.contains_key(id) {
            continue;
        }
        if let Some(owner) = adapter
            .fields(*id)?
            .iter()
            .find_map(|field| adapter.held_collection(&field.ty))
        {
            return Err(unsupported(&format!(
                "destructor of a struct holding `{}`",
                owner.name
            )));
        }
    }
    let mut records = Vec::new();
    for (id, name) in &adapter.records {
        let decl = &krate.type_decls[*id];
        let layout = decl
            .layout
            .get(out::TARGET)
            .ok_or_else(|| unsupported("missing target layout"))?;
        let variant = layout
            .variant_layouts
            .first()
            .and_then(Option::as_ref)
            .ok_or_else(|| unsupported("missing struct field layout"))?;
        let mut fields = Vec::new();
        for (field_id, field) in adapter.fields(*id)?.iter_enumerated() {
            let located = |error: String| {
                format!(
                    "{} in struct `{name}`, field `{}`: {error}",
                    refusal_location(&krate, source, field.span, decl.item_meta.span),
                    field.name,
                )
            };
            let ty = adapter.ty(&field.ty).map_err(located)?;
            if matches!(ty, Type::Record { .. } | Type::Unit) {
                return Err(located(unsupported("nested owned field")));
            }
            fields.push(out::Field {
                name: field.name.clone(),
                value_type: ty,
                offset: variant.field_offsets[field_id]
                    .chosen
                    .and_then(|v| u32::try_from(v).ok())
                    .ok_or_else(|| unsupported("missing field offset"))?,
            });
        }
        records.push(out::Record {
            name: name.clone(),
            size: concrete_size(&layout.size)?,
            alignment: concrete_size(&layout.align)?,
            fields,
            destructor: adapter
                .destructors
                .get(id)
                .map(|f| out::Destructor::Explicit(adapter.functions[f].clone()))
                .or_else(|| {
                    adapter
                        .drop_glues
                        .contains_key(id)
                        .then_some(out::Destructor::Implicit)
                }),
            symbolic: false,
        });
    }
    let mut enum_templates = BTreeMap::new();
    for (id, name) in &adapter.enums {
        if !krate.type_decls[*id].item_meta.is_local {
            if adapter
                .enums
                .iter()
                .any(|(other, n)| id != other && n == name)
                || adapter.records.values().any(|n| n == name)
            {
                return Err(unsupported("colliding ParseIntError type names"));
            }
            continue;
        }
        if krate.type_decls[*id].generics.types.is_empty() {
            if !adapter.enum_instances.borrow().names.contains(name) {
                adapter.record_local_enum(*id, name, Vec::new(), Vec::new())?;
            }
        } else {
            enum_templates.insert(name.clone(), adapter.enum_template(*id)?);
        }
    }
    let mut functions = Vec::new();
    let mut function_indices = BTreeMap::new();
    let glue_methods = adapter
        .drop_glues
        .values()
        .copied()
        .collect::<BTreeSet<_>>();
    // Each source file parsed once, for its functions' statements as written.
    let mut parsed_files = BTreeMap::<usize, Option<syn::File>>::new();
    let mut effects = generic_drops::Index::default();
    for (id, name) in &adapter.functions {
        if function_indices
            .insert(name.as_str(), functions.len())
            .is_some()
        {
            return Err(unsupported("colliding proof function names"));
        }
        let f = &krate.fun_decls[*id];
        adapter.scalar_iteration = matches!(&f.body, a::Body::Unstructured(body)
            if body.locals.locals.iter().any(|local|
                adapter.shared_iterator_element(&local.ty, false).is_some()));
        // A sidecar's generic block of a library function's name is the
        // library's, so the crate `Box`'s own `new<T>` has no name to state a
        // contract under, and its instances would take the library's.
        if f.generics.types.iter().next().is_some()
            && super::standard_library::is_library_generic(name)
        {
            return Err(unsupported("colliding proof function names"));
        }
        // An `impl Fn` parameter's type is the callable its bound names.
        *adapter.callable_parameters.borrow_mut() =
            adapter.callable_type_parameters(&f.generics)?.into();
        *adapter.copy_parameters.borrow_mut() = adapter.copy_type_parameters(&f.generics);
        // Preserve the compiler signature but never adapt the CFG of a
        // function covered by a project interface.
        if matches!(&f.body, a::Body::Extern(_))
            || (!interfaces.is_empty()
                && interfaces
                    .contains(crate::languages::rust::names::display_rust_names(name).as_ref()))
        {
            functions.push(out::Function {
                copy_parameters: adapter.copy_parameters.borrow().clone(),
                ..adapter.external_function(name, f)?
            });
            continue;
        }
        let a::Body::Unstructured(body) = &f.body else {
            return Err(unsupported("missing or non-CFG source body"));
        };
        // A closure's parameters are its captures, then the fields of its
        // argument tuple.
        let captures = adapter.closure_calls.get(id).map(|state| {
            adapter
                .closure_captures
                .get(state)
                .map(Vec::as_slice)
                .unwrap_or_default()
        });
        let mut current = match captures {
            Some(captures) => Cow::Owned(closures::closure_call_body(body, captures)?),
            None => Cow::Borrowed(body),
        };
        // Drop glue's parameter is unnamed; its sidecar contract, as a
        // `Drop` method's, names it `self`.
        let drop_glue = glue_methods.contains(id);
        if drop_glue && let Some(receiver) = current.to_mut().locals.locals.get_mut(1) {
            receiver.name.get_or_insert_with(|| "self".into());
        }
        // A block that can only reach a panic is one obligation.
        let (panic_messages, panic_pruned) = if let Some(rewritten) = adapter.panic_body(&current) {
            current = Cow::Owned(rewritten.body);
            (rewritten.messages, rewritten.pruned)
        } else {
            (BTreeMap::new(), BTreeSet::new())
        };
        for rewrite in [
            Adapter::option_try_body,
            Adapter::result_try_body,
            Adapter::box_free_body,
            |adapter: &Adapter, body: &u::ExprBody| Ok(adapter.box_place_drop_body(body)),
            |adapter: &Adapter, body: &u::ExprBody| Ok(adapter.referent_match_body(body)),
        ] {
            if let Some(rewritten) = rewrite(&adapter, &current).map_err(|e| {
                format!(
                    "{} in {name}: {e}",
                    refusal_location(&krate, source, current.span, f.item_meta.span)
                )
            })? {
                current = Cow::Owned(rewritten);
            }
        }
        let body = current.as_ref();
        let closure_inputs;
        let inputs = if let Some(captures) = captures {
            closure_inputs = closures::closure_parameter_types(&f.signature, captures)?;
            &closure_inputs
        } else {
            &f.signature.inputs
        };
        if adapter.crate_mode {
            let return_local = body
                .locals
                .locals
                .first()
                .ok_or_else(|| unsupported("missing function return local"))?;
            if body.locals.arg_count != inputs.len()
                || adapter.ty(&return_local.ty)? != adapter.ty(&f.signature.output)?
            {
                return Err(unsupported("function body return/argument signature"));
            }
            for (local, ty) in body
                .locals
                .locals
                .iter()
                .skip(1)
                .take(body.locals.arg_count)
                .zip(inputs)
            {
                if adapter.ty(&local.ty)? != adapter.ty(ty)? {
                    return Err(unsupported("function parameter local type"));
                }
            }
        }
        let (iterator_refs, iterator_discriminants) = protocol::bindings(&adapter, body)?;
        let enum_discriminants = adapter.enum_discriminants(body);
        let plumbing = adapter.closure_plumbing(body)?;
        let mut names = BTreeMap::new();
        let mut parameters = Vec::new();
        let mut locals = Vec::new();
        let mut local_names = BTreeSet::new();
        let mut occurrences = BTreeMap::<&str, usize>::new();
        let return_place = out::return_place_id();
        // The locals the source does not name, apart from the return slot.
        let mut temporaries = BTreeSet::new();
        let mut spellings = BTreeMap::new();
        let mut spelled = BTreeSet::new();
        for local in &body.locals.locals {
            if let Some(name) = &local.name {
                *occurrences.entry(name).or_default() += 1;
            }
        }
        for local in &body.locals.locals {
            if plumbing.elided.contains(&local.index)
                || enum_discriminants.contains_key(&local.index)
                || panic_pruned.contains(&local.index)
            {
                continue;
            }
            let param = local.index.index() > 0 && local.index.index() <= body.locals.arg_count;
            let n = if param {
                local
                    .name
                    .clone()
                    .ok_or_else(|| unsupported("unnamed parameter"))?
                    .into()
            } else if let Some(name) = &local.name
                && occurrences[name.as_str()] == 1
                && local.index.index() != 0
            {
                name.clone().into()
            } else if local.index.index() == 0 {
                return_place.clone()
            } else {
                // A source name bound more than once, as `word` in two
                // `Some(word)` arms or `iter` in nested `for` loops, is one
                // declaration per binding, each spelled as the source spells
                // it (`spellings`), as C's are. Unnamed locals use their
                // compiler IDs in a namespace disjoint from source names.
                let generated = MirLocalId::Compiler(
                    u32::try_from(local.index.index())
                        .map_err(|_| unsupported("local index exceeds u32"))?,
                );
                if let Some(name) = &local.name {
                    spellings.insert(generated.clone(), name.clone());
                    spelled.insert(local.index);
                }
                generated
            };
            // Record the capture's provenance independently of the identity
            // chosen above. The return place has its own typed identity.
            if local.index.index() != 0 && local.name.is_none() {
                temporaries.insert(n.clone());
            }
            if !local_names.insert(n.clone()) {
                return Err(unsupported("local identity collision"));
            }
            names.insert(local.index, n.clone());
            let place = out::Place {
                name: n,
                value_type: if iterator_discriminants.contains_key(&local.index) {
                    Type::Bool
                } else {
                    let ty = if local.index.index() > body.locals.arg_count && local.name.is_none()
                    {
                        adapter.box_access_type(&local.ty)
                    } else {
                        adapter.ty(&local.ty)
                    };
                    ty.map_err(|error| {
                        format!(
                            "{} in {name}: {error}",
                            refusal_location(&krate, source, local.span, f.item_meta.span)
                        )
                    })?
                },
                span: span(local.span),
            };
            if param {
                if !adapter.crate_mode && matches!(place.value_type, Type::Record { .. }) {
                    // Preserve the schema-3 value boundary and its existing diagnostic.
                    return Err("Rust value type outside direct scalar/reference lowering".into());
                }
                boundary_tuple(&place.value_type).map_err(|error| {
                    format!(
                        "{} in {name}: {error}",
                        refusal_location(&krate, source, local.span, f.item_meta.span)
                    )
                })?;
                parameters.push(place);
            } else {
                locals.push(place);
            }
        }
        let b = BodyAdapter {
            next_literal: Default::default(),
            adapter: &adapter,
            drop_glue,
            body,
            plumbing,
            names,
            spelled,
            iterator_refs,
            iterator_discriminants,
            enum_discriminants,
            unsized_objects: traits::unsized_objects(&adapter, body),
            coercions: std::cell::RefCell::new(Vec::new()),
        };
        // The function's statements as written, and the one each MIR
        // statement and terminator comes from: the innermost whose source
        // holds where it starts, in the function's own file (a macro's code
        // is where the macro is called).
        let item_span = f.item_meta.span.data();
        let parsed = parsed_files
            .entry(item_span.file_id.index())
            .or_insert_with(|| {
                krate
                    .files
                    .get(item_span.file_id)
                    .and_then(|file| file.contents.as_deref())
                    .and_then(super::source_statements::parse)
            });
        let written = parsed
            .as_ref()
            .and_then(|file| {
                super::source_statements::function_source(
                    file,
                    (item_span.beg.line as usize, item_span.beg.col as usize),
                )
            })
            .unwrap_or_default();
        let site_of = |span: a::Span| -> Option<u32> {
            let at = [Some(span.data()), span.generated_from_span()]
                .into_iter()
                .flatten()
                .find(|data| data.file_id == item_span.file_id)?;
            super::source_statements::innermost(
                &written.statements,
                (at.beg.line as usize, at.beg.col as usize),
            )
            .map(|index| index as u32)
        };
        let mut blocks = Vec::new();
        let mut coercions = Vec::new();
        let mut literal_initializers = BTreeMap::new();
        let mut ambiguous_literals = BTreeSet::new();
        let written_range = |span: a::Span| {
            let at = span.data();
            if at.file_id != item_span.file_id || span.generated_from_span().is_some() {
                return None;
            }
            Some((
                (at.beg.line as usize, at.beg.col as usize),
                (at.end.line as usize, at.end.col as usize),
            ))
        };
        // Find the scalar backing objects before converting storage markers.
        let mut borrowed_occurrences = BTreeMap::<_, Option<a::LocalId>>::new();
        if !written.borrows.is_empty() {
            for statement in b.body.body.iter().flat_map(|block| &block.statements) {
                if let u::StatementKind::Assign(_, a::Rvalue::Ref { place, .. }) = &statement.kind
                    && let Some(local) = place.as_local()
                    && b.names
                        .get(&local)
                        .is_some_and(|name| temporaries.contains(name))
                    && let Some(&ordinal) =
                        written_range(statement.span).and_then(|range| written.borrows.get(&range))
                    && b.adapter.ty(&place.ty).is_ok_and(|ty| ty.is_scalar())
                {
                    // A span shared by two different objects cannot identify either.
                    borrowed_occurrences
                        .entry(ordinal)
                        .and_modify(|object| {
                            if *object != Some(local) {
                                *object = None;
                            }
                        })
                        .or_insert(Some(local));
                }
            }
        }
        let borrowed_scalars: BTreeMap<_, _> = borrowed_occurrences
            .into_iter()
            .filter_map(|(ordinal, local)| Some((local?, ordinal)))
            .collect();
        for (id, block) in b.body.body.iter_enumerated() {
            if let Some(message) = panic_messages.get(&id) {
                blocks.push(out::MirBlock {
                    terminator_site: None,
                    statements: Vec::new(),
                    terminator: T::Panic {
                        message: message.clone(),
                    },
                });
                continue;
            }
            let mut statements: Vec<S> = Vec::new();
            let mut current_site = None;
            for s in &block.statements {
                let converted = if let u::StatementKind::StorageLive(local) = &s.kind
                    && borrowed_scalars.contains_key(local)
                {
                    vec![S::BeginStorage {
                        local: b.local(*local)?,
                    }]
                } else {
                    b.statement(s)
                        .map(|s| s.into_iter().collect::<Vec<_>>())
                        .map_err(|e| {
                            format!(
                                "{} in {name}: {e}",
                                refusal_location(&krate, source, s.span, f.item_meta.span)
                            )
                        })?
                };
                if converted.is_empty() {
                    continue;
                }
                let site = site_of(s.span);
                if site != current_site
                    && let Some(site) = site
                {
                    statements.push(S::Site { site });
                }
                current_site = site;
                let literal_local = match converted.as_slice() {
                    [
                        S::Assign {
                            target: E::Local { name },
                            value: E::Array { .. } | E::Repeat { .. } | E::EnumConstruct { .. },
                        },
                    ] => Some(name),
                    [S::Initialize { target, .. }] => Some(target),
                    _ => None,
                };
                if let Some(name) = literal_local
                    && temporaries.contains(name)
                    && let u::StatementKind::Assign(place, _) = &s.kind
                    && let Some(local) = place.as_local()
                    && let Some(range) = written_range(s.span)
                    && written_range(b.body.locals.locals[local].span) == Some(range)
                    && (written.compound_literals.contains_key(&range)
                        || matches!(place.ty.kind(), a::TyKind::Adt(r)
                            if b.adapter.drop_types.explicit.contains(&r.id)
                                && b.adapter.enums.contains_key(&r.id)))
                    && literal_initializers.insert(range, name.clone()).is_some()
                {
                    ambiguous_literals.insert(range);
                }
                statements.extend(converted);
            }
            let terminator_site = site_of(block.terminator.span);
            let conversion = if matches!(
                b.adapter.borrowed_protocol_call(&block.terminator)?,
                Some(protocol::BorrowedProtocolCall::Into { .. })
            ) {
                None
            } else {
                b.modeled_call(&block.terminator)?
            };
            let forwarding = matches!(
                b.adapter.borrowed_protocol_call(&block.terminator)?,
                Some(protocol::BorrowedProtocolCall::Into { .. })
            );
            let terminator = if forwarding {
                let u::TerminatorKind::Call { target, .. } = &block.terminator.kind else {
                    unreachable!()
                };
                Ok(T::Goto {
                    target: target.index(),
                })
            } else if let Some(conversion) = conversion {
                if terminator_site != current_site
                    && let Some(site) = terminator_site
                {
                    statements.push(S::Site { site });
                }
                statements.push(conversion);
                let u::TerminatorKind::Call { target, .. } = &block.terminator.kind else {
                    unreachable!();
                };
                Ok(T::Goto {
                    target: target.index(),
                })
            } else {
                b.terminator(&block.terminator)
            }
            .map_err(|e| {
                format!(
                    "{} in {name}: {e}",
                    refusal_location(&krate, source, block.terminator.span, f.item_meta.span)
                )
            })?;
            let wraps = b.coercions.take();
            if !wraps.is_empty() {
                let method = written_range(block.terminator.span)
                    .is_some_and(|range| written.method_calls.contains(&range));
                coercions.push((blocks.len(), method, wraps));
            }
            blocks.push(out::MirBlock {
                terminator_site,
                statements,
                terminator,
            });
        }
        if !f.generics.types.is_empty() && matches!(f.src, a::FunSource::Normal) {
            effects.record(&adapter, *id, body, &blocks);
        }
        ranges::check_inclusive_indices(&blocks)?;
        let object_bindings = traits::wrap_object_coercions(&mut blocks, coercions)?;
        protocol::split_next_branches(&mut blocks)?;
        user_iterators::test_user_next_results(&mut blocks, &adapter.user_iterator_nexts);
        panics::assert_branches(&mut blocks);
        adapter.slice_index_calls(&mut blocks, &locals)?;
        let parameter_types = parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
            .collect();
        temporaries::substitute_literals(&mut locals, &mut blocks, &temporaries, &parameter_types);
        temporaries::bind_component_places(&mut locals, &mut blocks, &temporaries);
        // Remove an adjacent transfer to a call's final argument before
        // folding its earlier arguments. Otherwise the copy in f(&*v, x)
        // separates the reborrow from its sole read.
        temporaries::bind_owned_call_arguments(&mut locals, &mut blocks, &temporaries);
        temporaries::bind_enum_operands(&mut locals, &mut blocks, &temporaries);
        temporaries::substitute_pure_values(
            &mut locals,
            &mut blocks,
            &temporaries,
            &constant_initializers,
        );
        temporaries::fold_callback_copies(&mut locals, &mut blocks, &temporaries, &parameter_types);
        // Dead pure writes, such as a drop flag or a discriminant the
        // branch re-tests, would otherwise hide a call result's shape.
        temporaries::remove_unused(&mut locals, &mut blocks, &temporaries);
        let nested = temporaries::slice_receivers(
            &mut locals,
            &mut blocks,
            &temporaries,
            &adapter.core_methods.borrow(),
        )?;
        adapter.nested_splits(&mut blocks, nested)?;
        temporaries::call_steps(&mut locals, &mut blocks, &temporaries, |name| {
            adapter
                .core_methods
                .borrow()
                .get(name)
                .and_then(super::standard_library::on_expiry)
                .is_some()
        });
        temporaries::collapse_iterator_moves(&mut locals, &mut blocks, &temporaries);
        temporaries::bind_range_payloads(&mut locals, &mut blocks, &temporaries);
        temporaries::bind_slice_payloads(&mut locals, &mut blocks, &temporaries);
        temporaries::bind_copied_slice_elements(&mut locals, &mut blocks, &temporaries);
        temporaries::return_values(&mut locals, &mut blocks, &return_place);
        temporaries::remove_unused(&mut locals, &mut blocks, &temporaries);
        temporaries::fold_try_result_aliases(&mut locals, &mut blocks, &temporaries);
        temporaries::fold_constructor_reborrows(&mut locals, &mut blocks, &temporaries);
        temporaries::fold_tuple_borrows(&mut locals, &mut blocks, &temporaries);
        temporaries::fold_returned_slice_lengths(&mut locals, &mut blocks, &temporaries);
        temporaries::bind_copied_enum_scrutinees(
            &mut locals,
            &mut blocks,
            &temporaries,
            &parameter_types,
        );
        temporaries::fold_borrowed_field_reads(&mut locals, &mut blocks, &parameter_types);
        let kept: BTreeSet<_> = locals.iter().map(|local| &local.name).collect();
        spellings.retain(|key, _| kept.contains(key));
        temporaries.retain(|key| kept.contains(key));
        // A constructor such as drop(Cleanup::Value(x)) materializes
        // a receiver whose contents the callee's precondition can read.
        // Keep the existing array and struct ordinals. Additional enum
        // constructors follow them in source order, independently of MIR
        // block order.
        let mut next = written.compound_literals.len();
        let mut compound_literals = BTreeMap::new();
        for (range, local) in literal_initializers {
            if kept.contains(&local) && !ambiguous_literals.contains(&range) {
                let ordinal = match written.compound_literals.get(&range) {
                    Some(&ordinal) => ordinal,
                    None => {
                        let ordinal = u32::try_from(next)
                            .map_err(|_| unsupported("too many compound literals"))?;
                        next += 1;
                        ordinal
                    }
                };
                compound_literals.insert(local, ordinal);
            }
        }
        let borrowed_scalars = borrowed_scalars
            .into_iter()
            .filter_map(|(local, ordinal)| {
                let name = b.names.get(&local)?;
                kept.contains(name).then(|| (name.clone(), ordinal))
            })
            .collect();
        functions.push(out::Function {
            sites: written
                .statements
                .iter()
                .map(|statement| statement.path.clone())
                .collect(),
            name: name.clone(),
            return_type: adapter
                .ty(&f.signature.output)
                .and_then(|ty| {
                    if ty.split_half().is_none() {
                        boundary_tuple(&ty)?;
                    }
                    Ok(ty)
                })
                .map_err(|error| {
                    format!(
                        "{} in {name}: {error}",
                        refusal_location(&krate, source, f.item_meta.span, f.item_meta.span)
                    )
                })?,
            parameters,
            body: vec![],
            mir: Some(out::MirBody {
                spellings,
                unnamed_locals: temporaries,
                compound_literals,
                borrowed_scalars,
                object_bindings,
                locals,
                blocks,
                return_place,
            }),
            external: false,
            captures: captures.map_or(0, <[_]>::len),
            implements: adapter.trait_impl_methods.get(id).cloned(),
            copy_parameters: adapter.copy_parameters.borrow().clone(),
            instance_of: None,
            core_method: None,
            span: span(f.item_meta.span),
        });
    }
    adapter.scalar_iteration = false;
    let generic_drops = effects.instantiate(&adapter, source)?;
    // Each crate trait's methods are external functions, whose contracts are
    // the interfaces. A call through the trait reaches whichever
    // implementation the value has, so every one must be imported, to be
    // checked against them.
    for id in krate.trait_decls.iter_indexed().map(|(id, _)| id) {
        if !adapter.interface_trait(id)? {
            continue;
        }
        for function in adapter.interface_functions(id)? {
            if function_indices.contains_key(function.name.as_str()) {
                return Err(unsupported("colliding proof function names"));
            }
            functions.push(function);
        }
    }
    // A call through `Keep<i32>` may run a generic implementation's method
    // at `i32`, whether or not one names that instance, so each is declared
    // and checked against that instance's interface.
    let mut instance_interfaces = BTreeMap::new();
    for imp in krate.trait_impls.iter() {
        adapter.generic_implementation_instances(imp, &mut instance_interfaces)?;
    }
    // Each instance of a generic function a call names is declared at its
    // types, with the generic function's parameter names; its contract is
    // the generic function's, which is verified once for every type.
    for (target, (id, types)) in adapter.generic_instances.borrow().iter() {
        let name = target.contract_name();
        if function_indices.contains_key(name.as_str()) {
            return Err(unsupported("colliding proof function names"));
        }
        let generic_name = adapter
            .functions
            .get(id)
            .ok_or_else(|| unsupported("unmodeled generic function"))?;
        let generic = &functions[function_indices[generic_name.as_str()]];
        let callee = &krate.fun_decls[*id];
        let (inputs, output) = adapter.signature_types_at(callee, types)?;
        let parameters = generic
            .parameters
            .iter()
            .zip(inputs)
            .map(|(parameter, value_type)| out::Place {
                name: parameter.name.clone(),
                value_type,
                span: parameter.span.clone(),
            })
            .collect();
        functions.push(out::Function {
            instance_of: Some(generic_name.clone()),
            implements: instance_interfaces.remove(&name),
            ..external_declaration(name, output, parameters, generic.span.clone())
        });
    }
    functions.extend(adapter.value_glue.take().into_values());
    for (name, function) in adapter.core_methods.take() {
        // A native integer slice has no opaque range interface. Its
        // conversion is only accepted as part of a checked Vec receiver.
        if indexed_methods::native_receiver(&function) {
            continue;
        }
        // The crate `Box`'s own `new<T>` would take the contract of the
        // library's, which its instances name alike, `Box::new<T>`.
        let (generic, _) = super::names::split_type_arguments(&name);
        if function_indices.contains_key(name.as_str())
            || function_indices.contains_key(generic.as_str())
        {
            return Err(unsupported("colliding proof function names"));
        }
        if let Some(loan) = super::standard_library::returned_loan(&function) {
            let expiry = loan.expiry.name();
            let (generic, _) = super::names::split_type_arguments(expiry);
            if function_indices.contains_key(expiry)
                || function_indices.contains_key(generic.as_str())
            {
                return Err(unsupported("colliding proof function names"));
            }
            functions.push(expiry_declaration(&function, &loan));
        }
        functions.push(function);
    }
    for imp in krate.trait_impls.iter() {
        let id = imp.impl_trait.id;
        if krate.trait_decls.get(id).is_none() || !adapter.interface_trait(id)? {
            continue;
        }
        if imp.methods.iter().count() != krate.trait_decls[id].methods.iter().count()
            || imp.methods.iter().any(|method| {
                let function = method.skip_binder.id;
                // A method the implementation does not write is the
                // trait's default, imported as the interface function.
                let default = krate.fun_decls.get(function).is_some_and(|f| {
                    matches!(&f.src, a::FunSource::TraitDefault { trait_ref, .. } if trait_ref.id == id)
                });
                !default && !adapter.trait_impl_methods.contains_key(&function)
            })
        {
            return Err(unsupported(
                "crate trait implementation method not imported",
            ));
        }
    }
    // Each instance of a generic struct the functions named. A field's type at the instance's arguments may name
    // further instances, `Option<Box<Node<T>>>`'s `Node<u32>`, which are laid
    // out in turn.
    let mut laid_out = BTreeSet::new();
    // Translating fields may enqueue another batch, including recursive references.
    while !adapter.record_instances.borrow().is_empty() {
        for (name, (id, arguments, spellings)) in adapter.record_instances.take() {
            if !laid_out.insert(name.clone()) {
                continue;
            }
            let declarations = adapter.fields(id)?;
            let instance = arguments.into_iter().map(Some).collect::<ParameterScope>();
            let concrete = spellings.iter().all(Option::is_some);
            let field_types = adapter.with_callable_parameters(instance, || {
                adapter.parameter_spellings.replace(spellings);
                declarations
                    .iter()
                    .map(|field| adapter.ty(&field.ty))
                    .collect::<Result<Vec<_>, _>>()
            })?;
            // An instance rustc states no layout for, such as one at an
            // abstract type, has terms for its size and offsets: rustc may
            // order its fields in any way.
            let mut least = 1;
            for ty in &field_types {
                least =
                    value_layouts::least_alignment(ty, &adapter.value_layouts.borrow())?.max(least);
            }
            let layout = adapter.record_layouts.borrow_mut().remove(&name);
            let symbolic = layout.is_none();
            if symbolic && concrete && adapter.instance_offsets.is_none() {
                return Err(format!(
                    "this capture has no field offsets for `{}`: it was made before Click \
                     recorded them. Capture the source again with `click capture`",
                    super::names::display_rust_names(&name)
                ));
            }
            let layout = layout.unwrap_or_else(|| value_layouts::RecordLayout {
                size: 0,
                alignment: least,
                offsets: vec![0; field_types.len()],
            });
            if layout.offsets.len() != field_types.len() {
                return Err(unsupported("generic struct layout of other fields"));
            }
            let fields = declarations
                .iter()
                .zip(field_types)
                .zip(layout.offsets)
                .map(|((field, value_type), offset)| out::Field {
                    name: field.name.clone(),
                    value_type,
                    offset,
                })
                .collect();
            let destructor = adapter
                .drop_glues
                .contains_key(&id)
                .then_some(out::Destructor::Implicit);
            records.push(out::Record {
                name,
                size: layout.size,
                alignment: layout.alignment,
                fields,
                destructor,
                symbolic,
            });
        }
    }
    let instances = adapter.enum_instances.into_inner();
    enum_templates.extend(instances.products);
    enums.extend(instances.ordered);
    Ok(out::RustExport {
        schema: out::SCHEMA,
        compiler_commit: profile::get().compiler_commit.clone(),
        target: out::TARGET.into(),
        edition: "2024".into(),
        overflow_checks: true,
        panic: "abort".into(),
        mir_opt_level: 0,
        logical_source: source.into(),
        records,
        enums,
        enum_templates,
        generic_drops,
        value_layouts: adapter
            .value_layouts
            .into_inner()
            .into_iter()
            .map(|(value_type, (size, alignment))| out::ValueLayout {
                value_type,
                size,
                alignment,
            })
            .collect(),
        functions,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn charon_refusal_locations_keep_file_and_line_together() {
        let artifact: ExtractionArtifact = serde_json::from_slice(NESTED_ARTIFACT).unwrap();
        let krate = &artifact.data.translated;
        let owner = krate
            .fun_decls
            .iter()
            .find(|f| f.item_meta.is_local)
            .unwrap()
            .item_meta
            .span;
        let mut local = owner.data();
        local.beg.line = 2;
        local.end = local.beg;
        let mut foreign = local;
        foreign.file_id = a::FileId::from_usize(99_999);
        foreign.beg.line = 45;
        foreign.end = foreign.beg;
        let local_location = refusal_location(krate, "nested.rs", a::Span::new(local, None), owner);
        assert_eq!(local_location, "nested.rs:2");
        // A crate's entry file need not be the enclosing function's file.
        assert_eq!(
            refusal_location(krate, "root.rs", a::Span::new(local, None), owner),
            local_location
        );
        // Prefer the direct caller location when the generated code is foreign.
        assert_eq!(
            refusal_location(
                krate,
                "nested.rs",
                a::Span::new(local, Some(foreign)),
                owner
            ),
            local_location
        );
        // Also accept a caller location recorded in generated_from_span.
        assert_eq!(
            refusal_location(
                krate,
                "nested.rs",
                a::Span::new(foreign, Some(local)),
                owner
            ),
            local_location
        );
        // Never attach a foreign line to the caller's filename.
        assert_eq!(
            refusal_location(krate, "nested.rs", a::Span::new(foreign, None), owner),
            format!("nested.rs:{}", owner.data().beg.line)
        );
    }

    fn loop_array_copy_export() -> out::RustExport {
        let source = include_bytes!("../../../design/charon-trial/loop-array-copy/quad.rs");
        let config: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../design/charon-trial/loop-array-copy/click.project.json"
        ))
        .unwrap();
        let config = serde_json::from_value(config["units"]["quad"]["crate"].clone()).unwrap();
        let sources = BTreeMap::from([("quad.rs".into(), source.to_vec())]);
        decode_crate(
            include_bytes!(
                "../../../design/charon-trial/loop-array-copy/.click/captures/quad/quad.rs.ullbc"
            ),
            "quad.rs",
            source,
            Some(&config),
            Some(&sources),
        )
        .unwrap()
    }

    #[test]
    fn charon_array_storage_starts_keep_layout_and_lowering_compact() {
        let original = loop_array_copy_export();
        fn shape(s: &crate::kernel::ProgramStatement) -> (usize, usize) {
            use crate::kernel::ProgramStatement;
            match s {
                ProgramStatement::Seq(statements) => {
                    let mut total = (statements.len() - 1, 0);
                    for statement in statements.iter() {
                        let part = shape(statement);
                        total = (total.0 + part.0, total.1 + part.1);
                    }
                    total
                }
                ProgramStatement::DeclareAggregate { layout, .. } => (1, layout.fields().len()),
                ProgramStatement::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    let a = shape(then_branch);
                    let b = shape(else_branch);
                    (1 + a.0 + b.0, a.1 + b.1)
                }
                ProgramStatement::Loop { body, .. } => {
                    let a = shape(body);
                    (1 + a.0, a.1)
                }
                _ => (1, 0),
            }
        }
        let mut samples = Vec::new();
        for length in [4, 1024, 1_000_000] {
            let mut export = original.clone();
            let mir = export
                .functions
                .iter_mut()
                .find(|f| f.name.ends_with("I4_walk"))
                .unwrap()
                .mir
                .as_mut()
                .unwrap();
            let local = mir.locals.iter_mut().find(|p| p.name == "array").unwrap();
            let Type::Array { length: count, .. } = &mut local.value_type else {
                unreachable!()
            };
            *count = length;
            // Only examine storage lowering: remove the four-element copy,
            // whose type deliberately does not change with the test length.
            for block in &mut mir.blocks {
                block.statements.retain(|s| !matches!(s, S::Assign { target: E::Local { name }, .. } if name == "array"));
            }
            let (functions, _) = super::super::lowering::lower(&export).unwrap();
            let walk = functions
                .iter()
                .find(|f| f.name().ends_with("I4_walk"))
                .unwrap()
                .to_kernel_function();
            samples.push(shape(walk.body()));
        }
        assert!(
            samples.iter().all(|sample| *sample == samples[0]),
            "{samples:?}"
        );
    }

    use super::*;
    const ARTIFACT: &[u8] =
        include_bytes!("../../../design/charon-trial/.click/captures/trial/trial.rs.ullbc");
    const SOURCE: &[u8] = include_bytes!("../../../design/charon-trial/trial.rs");

    const ARRAY_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/conversions-arrays/.click/captures/arrays/arrays.rs.ullbc"
    );
    const ARRAY_SOURCE: &[u8] =
        include_bytes!("../../../design/charon-trial/conversions-arrays/arrays.rs");

    #[test]
    fn charon_chunks_keep_state_and_owned_moves() {
        let export = decode(
            include_bytes!(
                "../../../design/charon-trial/chunks/.click/captures/chunks/chunks.rs.ullbc"
            ),
            "chunks.rs",
            include_bytes!("../../../design/charon-trial/chunks/chunks.rs"),
        )
        .unwrap();
        let walk = export
            .functions
            .iter()
            .find(|f| f.name == "walk")
            .unwrap()
            .mir
            .as_ref()
            .unwrap();
        assert!(
            walk.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s, S::ChunkMove { .. }))
        );
        assert_eq!(
            walk.blocks
                .iter()
                .filter(|b| matches!(
                    b.terminator,
                    T::If {
                        condition: E::ChunkHasNext { .. },
                        ..
                    }
                ))
                .count(),
            1
        );
        assert_eq!(
            walk.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter(|s| matches!(s, S::ChunkNext { .. }))
                .count(),
            2
        );
    }

    const OPERATOR_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/assignment-operators/.click/captures/operators/operators.rs.ullbc"
    );
    const OPERATOR_SOURCE: &[u8] =
        include_bytes!("../../../design/charon-trial/assignment-operators/operators.rs");

    #[test]
    fn charon_assignment_operators_import_source_bodies_and_ordinary_calls() {
        let export = decode(OPERATOR_ARTIFACT, "operators.rs", OPERATOR_SOURCE).unwrap();
        for (caller, method) in [
            ("scaled", "U32X4_mul_assign_u32"),
            ("reduced", "U32X4_rem_assign_u32"),
            ("added", "U32X4_add_assign_ref_U32X4"),
        ] {
            let body = export.functions.iter().find(|f| f.name == method).unwrap();
            assert!(body.mir.is_some() && body.body.is_empty());
            let caller = export.functions.iter().find(|f| f.name == caller).unwrap();
            assert!(
                caller.mir.as_ref().unwrap().blocks.iter().any(
                    |b| matches!(&b.terminator, T::Call { function, .. } if function.source_name() == Some(method))
                )
            );
        }
    }

    #[test]
    fn charon_assignment_operators_reject_forged_identity_signatures_and_calls() {
        for mutation in 0..15 {
            let mut artifact: ExtractionArtifact =
                serde_json::from_slice(OPERATOR_ARTIFACT).unwrap();
            let krate = &mut artifact.data.translated;
            if mutation < 12 {
                let f = krate.fun_decls.iter_mut().find(|f| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(n, _)) if n == "mul_assign")).unwrap();
                let a::FunSource::TraitImpl {
                    trait_ref,
                    impl_ref,
                    ..
                } = &f.src
                else {
                    panic!()
                };
                match mutation {
                    0 => krate.trait_decls[trait_ref.id].item_meta.is_local = true,
                    1 => krate.trait_decls[trait_ref.id].is_unsafe = true,
                    2 => {
                        krate.trait_decls[trait_ref.id].item_meta.name.name[0] =
                            a::PathElem::Ident("impostor".into(), a::Disambiguator::ZERO)
                    }
                    3 => {
                        krate.trait_decls[trait_ref.id].item_meta.lang_item =
                            Some(LangItem::AddAssign)
                    }
                    4 => krate.trait_impls[impl_ref.id].is_negative = true,
                    5 => krate.trait_impls[impl_ref.id].is_unsafe = true,
                    6 => krate.trait_impls[impl_ref.id].item_meta.is_local = false,
                    7 => f.signature.is_unsafe = true,
                    8 => f.signature.output = f.signature.inputs[1].clone(),
                    9 => f.signature.inputs[0] = f.signature.inputs[1].clone(),
                    10 => f.signature.inputs[1] = f.signature.inputs[0].clone(),
                    11 => {
                        f.item_meta.name.name[2] =
                            a::PathElem::Ident("add_assign".into(), a::Disambiguator::ZERO)
                    }
                    _ => unreachable!(),
                }
            } else {
                let f = krate.fun_decls.iter_mut().find(|f| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(n, _)) if n == "scaled")).unwrap();
                let a::Body::Unstructured(body) = &mut f.body else {
                    panic!()
                };
                let call = body
                    .body
                    .iter_mut()
                    .find_map(|b| match &mut b.terminator.kind {
                        u::TerminatorKind::Call { call, .. } => Some(call),
                        _ => None,
                    })
                    .unwrap();
                match mutation {
                    12 => call.args[0] = call.args[1].clone(),
                    13 => call.args.clear(),
                    14 => {
                        let a::FnOperand::Regular(ptr) = &mut call.func else {
                            panic!()
                        };
                        ptr.generics.regions.clear();
                    }
                    _ => unreachable!(),
                }
            }
            assert!(
                decode(
                    &serde_json::to_vec(&artifact).unwrap(),
                    "operators.rs",
                    OPERATOR_SOURCE
                )
                .is_err(),
                "mutation {mutation}"
            );
        }
    }

    const ITERATION_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/array-iteration/.click/captures/iteration/iteration.rs.ullbc"
    );
    const ITERATION_SOURCE: &[u8] =
        include_bytes!("../../../design/charon-trial/array-iteration/iteration.rs");

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn charon_shared_iteration_rejects_forged_declarations_signatures_and_paths() {
        check_next_mutations(
            ITERATION_ARTIFACT,
            "iteration.rs",
            ITERATION_SOURCE,
            &[NextMutation::ImpostorPath, NextMutation::MissingInput],
        );
    }

    #[cfg(not(feature = "fast-gate"))]
    #[derive(Clone, Copy, Debug)]
    enum NextMutation {
        LocalMethod,
        Unsafe,
        Output,
        TraitName,
        NegativeImpl,
        LocalOption,
        ImpostorPath,
        MissingInput,
        MissingReceiver,
    }

    #[cfg(not(feature = "fast-gate"))]
    fn check_next_mutations(bytes: &[u8], file: &str, source: &[u8], extra: &[NextMutation]) {
        use NextMutation::*;
        for mutation in [
            LocalMethod,
            Unsafe,
            Output,
            TraitName,
            NegativeImpl,
            LocalOption,
        ]
        .into_iter()
        .chain(extra.iter().copied())
        {
            let mut artifact: ExtractionArtifact = serde_json::from_slice(bytes).unwrap();
            let krate = &mut artifact.data.translated;
            let callee = krate.fun_decls.iter_mut().find(|f| {
                matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "next")
            }).unwrap();
            let a::FunSource::TraitImpl {
                trait_ref,
                impl_ref,
                ..
            } = &callee.src
            else {
                panic!()
            };
            let imp = &mut krate.trait_impls[impl_ref.id];
            match mutation {
                LocalMethod => callee.item_meta.is_local = true,
                Unsafe => callee.signature.is_unsafe = true,
                Output => callee.signature.output = callee.signature.inputs[0].clone(),
                TraitName => {
                    krate.trait_decls[trait_ref.id].item_meta.diagnostic_item =
                        Some("Lookalike".into())
                }
                NegativeImpl => imp.is_negative = true,
                LocalOption => {
                    krate
                        .type_decls
                        .iter_mut()
                        .find(|t| t.item_meta.lang_item == Some(LangItem::Option))
                        .unwrap()
                        .item_meta
                        .is_local = true
                }
                ImpostorPath => {
                    let impostor = a::PathElem::Ident("impostor".into(), a::Disambiguator::ZERO);
                    imp.item_meta.name.name[0] = impostor.clone();
                    callee.item_meta.name.name[0] = impostor;
                }
                MissingInput => callee.signature.inputs.clear(),
                MissingReceiver => imp.impl_trait.generics.types.clear(),
            }
            assert!(
                decode(&serde_json::to_vec(&artifact).unwrap(), file, source).is_err(),
                "{file} {mutation:?}"
            );
        }
    }

    const FIELDS_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/array-fields/.click/captures/fields/fields.rs.ullbc"
    );
    const FIELDS_SOURCE: &[u8] =
        include_bytes!("../../../design/charon-trial/array-fields/fields.rs");
    #[test]
    fn charon_array_fields_reject_overlapping_layouts_and_forged_mutability() {
        let mut export = decode(FIELDS_ARTIFACT, "fields.rs", FIELDS_SOURCE).unwrap();
        let original = export.clone();
        let record = export
            .records
            .iter_mut()
            .find(|r| r.name == "Lanes")
            .unwrap();
        record
            .fields
            .iter_mut()
            .find(|f| f.name == "marker")
            .unwrap()
            .offset = 0;
        assert!(
            super::super::lowering::lower(&export)
                .unwrap_err()
                .contains("invalid layout")
        );
        export = original;
        let function = export
            .functions
            .iter_mut()
            .find(|f| f.name == "borrowed_first")
            .unwrap();
        // The field borrow is a statement's value or, passed to a call, the
        // call's argument.
        let mut changed = false;
        for block in &mut function.mir.as_mut().unwrap().blocks {
            let arguments = match &mut block.terminator {
                T::Call { arguments, .. } => arguments.iter_mut().collect::<Vec<_>>(),
                _ => Vec::new(),
            };
            let values = block
                .statements
                .iter_mut()
                .filter_map(|statement| match statement {
                    S::Assign { value, .. } => Some(value),
                    _ => None,
                })
                .chain(arguments);
            for value in values {
                if let E::Borrow {
                    value_type: Type::Reference { mutable, .. },
                    place,
                } = value
                    && matches!(place.as_ref(), E::Field { .. })
                {
                    *mutable = true;
                    changed = true;
                }
            }
        }
        assert!(changed);
        let Err(error) = super::super::lowering::lower(&export) else {
            panic!("forged mutable array borrow must be rejected");
        };
        assert!(error.contains("mutable array field borrow"));
    }

    const ARITHMETIC_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/arithmetic/.click/captures/arithmetic/arithmetic.rs.ullbc"
    );
    const ARITHMETIC_SOURCE: &[u8] =
        include_bytes!("../../../design/charon-trial/arithmetic/arithmetic.rs");

    #[test]
    fn charon_checksum_operators_reject_wrapping_and_unchecked_modes() {
        for name in ["quotient", "reduce", "wide_left", "wide_right"] {
            for mode in [a::OverflowMode::Wrap, a::OverflowMode::UB] {
                let mut artifact: ExtractionArtifact =
                    serde_json::from_slice(ARITHMETIC_ARTIFACT).unwrap();
                let function = artifact.data.translated.fun_decls.iter_mut().find(|f| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(n, _)) if n == name)).unwrap();
                let a::Body::Unstructured(body) = &mut function.body else {
                    panic!()
                };
                let mut changed = false;
                for statement in body.body.iter_mut().flat_map(|block| &mut block.statements) {
                    let u::StatementKind::Assign(_, a::Rvalue::BinaryOp(operator, _, _)) =
                        &mut statement.kind
                    else {
                        continue;
                    };
                    match operator {
                        a::BinOp::Div(m)
                        | a::BinOp::Rem(m)
                        | a::BinOp::Shl(m)
                        | a::BinOp::Shr(m) => {
                            *m = mode;
                            changed = true;
                        }
                        _ => (),
                    }
                }
                assert!(changed);
                let error = decode(
                    &serde_json::to_vec(&artifact).unwrap(),
                    "arithmetic.rs",
                    ARITHMETIC_SOURCE,
                )
                .unwrap_err();
                assert!(
                    error.contains("binary operation or overflow mode"),
                    "{error}"
                );
            }
        }
    }

    #[test]
    fn charon_checksum_unsigned_operator_types_must_match() {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(ARITHMETIC_ARTIFACT).unwrap();
        let function = artifact.data.translated.fun_decls.iter_mut().find(|f| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(n, _)) if n == "quotient")).unwrap();
        let a::Body::Unstructured(body) = &mut function.body else {
            panic!()
        };
        let mut changed = false;
        for statement in body.body.iter_mut().flat_map(|block| &mut block.statements) {
            let u::StatementKind::Assign(_, a::Rvalue::BinaryOp(a::BinOp::Div(_), _, operand)) =
                &mut statement.kind
            else {
                continue;
            };
            let (a::Operand::Copy(right) | a::Operand::Move(right)) = operand else {
                continue;
            };
            right.ty =
                a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(a::UIntTy::U16)))
                    .into_ty();
            changed = true;
        }
        assert!(changed);
        assert!(
            decode(
                &serde_json::to_vec(&artifact).unwrap(),
                "arithmetic.rs",
                ARITHMETIC_SOURCE
            )
            .is_err()
        );
    }

    const NESTED_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/nested/.click/captures/nested/nested.rs.ullbc"
    );
    const NESTED_SOURCE: &[u8] = include_bytes!("../../../design/charon-trial/nested/nested.rs");

    #[test]
    fn charon_nested_loops_keep_distinct_iterator_identities() {
        let export = decode(NESTED_ARTIFACT, "nested.rs", NESTED_SOURCE).unwrap();
        let mir = export
            .functions
            .iter()
            .find(|f| f.name == "nested")
            .unwrap()
            .mir
            .as_ref()
            .unwrap();
        assert_eq!(
            mir.locals
                .iter()
                .map(|p| &p.name)
                .collect::<BTreeSet<_>>()
                .len(),
            mir.locals.len()
        );
        assert_eq!(
            mir.blocks
                .iter()
                .filter(|b| matches!(
                    b.terminator,
                    T::If {
                        condition: E::ChunkHasNext { .. },
                        ..
                    }
                ))
                .count(),
            2
        );
        let (functions, _) = super::super::lowering::lower(&export).unwrap();
        let kernel = functions
            .iter()
            .find(|f| f.name() == "nested")
            .unwrap()
            .to_kernel_function();
        fn visit(s: &crate::kernel::ProgramStatement, depth: usize, loops: &mut Vec<usize>) {
            use crate::kernel::ProgramStatement as C;
            match s {
                C::Seq(statements) => {
                    for statement in statements.iter() {
                        visit(statement, depth, loops);
                    }
                }
                C::Loop { body, .. } => {
                    loops.push(depth);
                    visit(body, depth + 1, loops);
                }
                C::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    visit(then_branch, depth, loops);
                    visit(else_branch, depth, loops);
                }
                _ => (),
            }
        }
        let mut loops = Vec::new();
        visit(kernel.body(), 0, &mut loops);
        assert_eq!(loops, [0, 1]);
    }

    #[test]
    fn charon_compiler_locals_have_typed_identities_disjoint_from_source_names() {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(NESTED_ARTIFACT).unwrap();
        let body = artifact.data.translated.fun_decls.iter_mut().find_map(|function| {
            if !matches!(function.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "nested") { return None; }
            let a::Body::Unstructured(body) = &mut function.body else { return None; };
            Some(body)
        }).unwrap();
        // A source local named `result` is independent of the return ID.
        body.locals.locals[a::LocalId::from_usize(1)].name = Some("result".into());
        // `tail` survives lowering and is used for the return value.
        body.locals.locals[a::LocalId::from_usize(4)].name = Some("__rust_mir_8".into());
        let mut export = decode(
            &serde_json::to_vec(&artifact).unwrap(),
            "nested.rs",
            NESTED_SOURCE,
        )
        .unwrap();
        let function = export
            .functions
            .iter()
            .find(|f| f.name == "nested")
            .unwrap();
        let names = function
            .parameters
            .iter()
            .chain(&function.mir.as_ref().unwrap().locals)
            .map(|p| &p.name)
            .collect::<Vec<_>>();
        assert_eq!(
            names.iter().copied().collect::<BTreeSet<_>>().len(),
            names.len()
        );
        assert!(names.iter().any(|n| n.source_name() == Some("result")));
        assert_eq!(
            function.mir.as_ref().unwrap().return_place,
            out::return_place_id()
        );
        assert!(names.iter().any(|n| **n == MirLocalId::Compiler(8)));
        assert!(
            names
                .iter()
                .any(|n| n.source_name() == Some("__rust_mir_8"))
        );
        super::super::lowering::lower(&export).unwrap();

        let function = export
            .functions
            .iter_mut()
            .find(|f| f.name == "nested")
            .unwrap();
        let mir = function.mir.as_mut().unwrap();
        let saved_value = MirLocalId::from("saved_value");
        mir.locals.push(out::Place {
            name: saved_value.clone(),
            value_type: Type::I32,
            span: function.span.clone(),
        });
        mir.unnamed_locals.insert(saved_value);
        let Err(error) = super::super::lowering::lower(&export) else {
            panic!("an invented spelling passed as a source declaration");
        };
        assert!(
            error.contains(
                "unsupported Rust construct: an unnamed compiler local has a source spelling"
            ),
            "{error}"
        );
    }

    #[test]
    fn charon_array_unsize_rejects_mismatched_metadata_and_reference_types() {
        for mutation in 0..4 {
            let mut artifact: ExtractionArtifact = serde_json::from_slice(NESTED_ARTIFACT).unwrap();
            let mut changed = false;
            'functions: for function in artifact.data.translated.fun_decls.iter_mut() {
                let a::Body::Unstructured(body) = &mut function.body else {
                    continue;
                };
                for statement in body.body.iter_mut().flat_map(|block| &mut block.statements) {
                    let u::StatementKind::Assign(
                        _,
                        a::Rvalue::UnaryOp(
                            a::UnOp::Cast(a::CastKind::Unsize(
                                source,
                                destination,
                                a::UnsizingMetadata::Length(length),
                            )),
                            _,
                        ),
                    ) = &mut statement.kind
                    else {
                        continue;
                    };
                    match mutation {
                        0 => *length = a::ConstantExpr::mk_usize(9),
                        1 => std::mem::swap(source, destination),
                        2 => source.with_kind_mut(|kind| {
                            let a::TyKind::Ref(_, _, ref_kind) = kind else {
                                panic!()
                            };
                            *ref_kind = a::RefKind::Mut;
                        }),
                        3 => destination.with_kind_mut(|kind| {
                            let a::TyKind::Ref(_, _, ref_kind) = kind else {
                                panic!()
                            };
                            *ref_kind = a::RefKind::Mut;
                        }),
                        _ => unreachable!(),
                    }
                    changed = true;
                    break 'functions;
                }
            }
            assert!(changed);
            assert!(
                decode(
                    &serde_json::to_vec(&artifact).unwrap(),
                    "nested.rs",
                    NESTED_SOURCE
                )
                .is_err(),
                "mutation {mutation}"
            );
        }
    }

    const CHUNK_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/chunks/.click/captures/chunks/chunks.rs.ullbc"
    );
    const CHUNK_SOURCE: &[u8] = include_bytes!("../../../design/charon-trial/chunks/chunks.rs");

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn charon_chunk_models_check_resolved_identity_and_signature() {
        check_next_mutations(
            CHUNK_ARTIFACT,
            "chunks.rs",
            CHUNK_SOURCE,
            &[NextMutation::MissingReceiver],
        );
    }

    #[test]
    fn charon_chunk_option_projection_checks_variant_and_field() {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(CHUNK_ARTIFACT).unwrap();
        let mut changed = false;
        for function in artifact.data.translated.fun_decls.iter_mut() {
            let a::Body::Unstructured(body) = &mut function.body else {
                continue;
            };
            for statement in body.body.iter_mut().flat_map(|block| &mut block.statements) {
                let u::StatementKind::Assign(_, a::Rvalue::Use(a::Operand::Copy(place), _)) =
                    &mut statement.kind
                else {
                    continue;
                };
                let a::PlaceKind::Projection(_, a::ProjectionElem::Field(Some(variant), field)) =
                    &mut place.kind
                else {
                    continue;
                };
                if variant.index() == 1 && field.index() == 0 {
                    *field = a::FieldId::from_usize(1);
                    changed = true;
                }
            }
        }
        assert!(changed);
        let error = decode(
            &serde_json::to_vec(&artifact).unwrap(),
            "chunks.rs",
            CHUNK_SOURCE,
        )
        .unwrap_err();
        assert!(error.contains("iterator Option projection"), "{error}");
    }

    const SLICE_ARTIFACT: &[u8] = include_bytes!(
        "../../../design/charon-trial/slices/.click/captures/slices/slices.rs.ullbc"
    );
    const SLICE_SOURCE: &[u8] = include_bytes!("../../../design/charon-trial/slices/slices.rs");

    #[test]
    fn charon_slice_length_checks_declaration_identity_and_types() {
        for mutation in 0..4 {
            let mut artifact: ExtractionArtifact = serde_json::from_slice(SLICE_ARTIFACT).unwrap();
            let callee = artifact
                .data
                .translated
                .fun_decls
                .iter_mut()
                .find(|f| f.item_meta.lang_item == Some(LangItem::SliceLen))
                .unwrap();
            match mutation {
                0 => callee.item_meta.lang_item = None,
                1 => callee.item_meta.is_local = true,
                2 => callee.signature.is_unsafe = true,
                3 => callee.signature.inputs.clear(),
                _ => unreachable!(),
            }
            assert!(
                decode(
                    &serde_json::to_vec(&artifact).unwrap(),
                    "slices.rs",
                    SLICE_SOURCE
                )
                .is_err()
            );
        }
    }

    #[test]
    fn charon_slice_reborrow_rejects_unrelated_metadata() {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(SLICE_ARTIFACT).unwrap();
        let mut changed = false;
        for function in artifact.data.translated.fun_decls.iter_mut() {
            let a::Body::Unstructured(body) = &mut function.body else {
                continue;
            };
            for statement in body.body.iter_mut().flat_map(|block| &mut block.statements) {
                let u::StatementKind::Assign(
                    _,
                    a::Rvalue::Ref {
                        place,
                        ptr_metadata,
                        ..
                    },
                ) = &mut statement.kind
                else {
                    continue;
                };
                if !byte_slice(&place.ty) {
                    continue;
                }
                let (a::Operand::Copy(metadata) | a::Operand::Move(metadata)) = ptr_metadata else {
                    panic!("expected slice metadata projection")
                };
                let a::PlaceKind::Projection(base, a::ProjectionElem::PtrMetadata) =
                    &mut metadata.kind
                else {
                    panic!("expected slice metadata projection")
                };
                base.kind = a::PlaceKind::Local(a::LocalId::from_usize(0));
                changed = true;
            }
        }
        assert!(changed);
        let error = decode(
            &serde_json::to_vec(&artifact).unwrap(),
            "slices.rs",
            SLICE_SOURCE,
        )
        .unwrap_err();
        assert!(error.contains("pointer/metadata/type mismatch"), "{error}");
    }

    #[test]
    fn charon_unsigned_from_checks_resolved_identity_and_signature() {
        for mutation in 0..4 {
            let mut artifact: ExtractionArtifact = serde_json::from_slice(ARRAY_ARTIFACT).unwrap();
            let tr = artifact
                .data
                .translated
                .trait_decls
                .iter_mut()
                .find(|tr| tr.item_meta.diagnostic_item.as_deref() == Some("From"))
                .unwrap();
            let trait_id = tr.def_id;
            if mutation == 0 {
                tr.item_meta.diagnostic_item = Some("Lookalike".into());
            }
            if mutation == 1 {
                tr.item_meta.is_local = true;
            }
            let callee = artifact.data.translated.fun_decls.iter_mut().find(|f| matches!(&f.src, a::FunSource::TraitImpl { trait_ref, .. } if trait_ref.id == trait_id)).unwrap();
            if mutation == 2 {
                callee.signature.output = callee.signature.inputs[0].clone();
            }
            if mutation == 3 {
                callee.signature.is_unsafe = true;
            }
            assert!(
                decode(
                    &serde_json::to_vec(&artifact).unwrap(),
                    "arrays.rs",
                    ARRAY_SOURCE
                )
                .is_err()
            );
        }
    }

    #[test]
    fn charon_borrowed_iterator_forwarding_keeps_one_state_and_checks_declarations() {
        const ARTIFACT: &[u8] = include_bytes!(
            "../../../design/charon-trial/borrowed-chunks/.click/captures/chunks/chunks.rs.ullbc"
        );
        const SOURCE: &[u8] =
            include_bytes!("../../../design/charon-trial/borrowed-chunks/chunks.rs");
        let export = decode(ARTIFACT, "chunks.rs", SOURCE).unwrap();
        let mir = export
            .functions
            .iter()
            .find(|f| f.name == "cover")
            .unwrap()
            .mir
            .as_ref()
            .unwrap();
        assert_eq!(
            mir.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter(|s| matches!(s, S::ChunkInitialize { .. }))
                .count(),
            1
        );
        assert!(
            !mir.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s, S::ChunkMove { .. }))
        );
        let next_states: Vec<_> = mir
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                S::ChunkNext { iterator, .. } => Some(iterator),
                _ => None,
            })
            .collect();
        assert_eq!(next_states.len(), 2);
        assert!(next_states.iter().all(|name| *name == "chunks"));
        for mutation in 0..6 {
            let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
            let wrapper = artifact.data.translated.fun_decls.iter_mut().find(|f| {
                f.item_meta.name.name.last().is_some_and(|p| matches!(p, a::PathElem::Ident(name, _) if name == "next"))
                    && matches!(f.signature.inputs.as_slice(), [input] if matches!(input.kind(), a::TyKind::Ref(_, p, _) if matches!(p.kind(), a::TyKind::Ref(..))))
            }).unwrap();
            let a::FunSource::TraitImpl {
                trait_ref,
                impl_ref,
                ..
            } = &wrapper.src
            else {
                unreachable!()
            };
            let trait_id = trait_ref.id;
            let impl_id = impl_ref.id;
            match mutation {
                0 => wrapper.signature.is_unsafe = true,
                1 => wrapper.signature.is_variadic = true,
                2 => wrapper.signature.output = wrapper.signature.inputs[0].clone(),
                3 => {
                    artifact.data.translated.trait_decls[trait_id]
                        .item_meta
                        .diagnostic_item = Some("Lookalike".into())
                }
                4 => artifact.data.translated.trait_impls[impl_id].is_negative = true,
                5 => wrapper.item_meta.is_local = true,
                _ => unreachable!(),
            }
            assert!(
                decode(&serde_json::to_vec(&artifact).unwrap(), "chunks.rs", SOURCE).is_err(),
                "mutation {mutation}"
            );
        }
        let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
        let function = artifact
            .data
            .translated
            .fun_decls
            .iter_mut()
            .find(|f| f.item_meta.is_local)
            .unwrap();
        let a::Body::Unstructured(body) = &mut function.body else {
            unreachable!()
        };
        let mut changed = false;
        for statement in body.body.iter_mut().flat_map(|b| &mut b.statements) {
            if let u::StatementKind::Assign(target, a::Rvalue::Use(operand, _)) =
                &mut statement.kind
                && matches!(target.ty.kind(), a::TyKind::Ref(_, _, a::RefKind::Mut))
                && let a::Operand::Move(place) = operand
            {
                *operand = a::Operand::Copy(place.clone());
                changed = true;
                break;
            }
        }
        assert!(changed, "fixture must exercise a mutable-reference move");
        let error =
            decode(&serde_json::to_vec(&artifact).unwrap(), "chunks.rs", SOURCE).unwrap_err();
        assert!(error.contains("iterator reference assignment"), "{error}");
    }

    #[test]
    fn charon_borrowed_loop_keeps_a_real_while_guard() {
        let export = decode(
            include_bytes!(
                "../../../design/charon-trial/borrowed-loop/.click/captures/loop/loop.rs.ullbc"
            ),
            "loop.rs",
            include_bytes!("../../../design/charon-trial/borrowed-loop/loop.rs"),
        )
        .unwrap();
        let (functions, _) = super::super::lowering::lower(&export).unwrap();
        let function = functions
            .iter()
            .find(|f| f.name() == "guarded_walk")
            .unwrap()
            .to_kernel_function();
        fn visit(statement: &crate::kernel::ProgramStatement, guards: &mut Vec<String>) {
            use crate::kernel::ProgramStatement as C;
            match statement {
                C::Seq(statements) => {
                    for statement in statements.iter() {
                        visit(statement, guards);
                    }
                }
                C::Loop { test, body, .. } => {
                    let condition = test
                        .source_condition()
                        .expect("reconstructed while has one decision");
                    guards.push(format!("{condition:?}"));
                    visit(body, guards);
                }
                C::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    visit(then_branch, guards);
                    visit(else_branch, guards);
                }
                C::Break => panic!("a reconstructed while must not add an artificial break"),
                _ => {}
            }
        }
        let mut guards = Vec::new();
        visit(function.body(), &mut guards);
        assert_eq!(
            guards,
            ["LessThan(Variable(Named(\"i\")), Variable(Named(\"n\")))"]
        );
    }

    #[test]
    fn charon_trial_rejects_partial_or_incompatible_extraction() {
        let mutations: [fn(&mut ExtractionArtifact); 5] = [
            |a| a.data.has_errors = true,
            |a| a.compiler_commit = "untrusted-compiler".into(),
            |a| a.flags[3] = "-Coverflow-checks=off".into(),
            |a| a.data.translated.options.skip_borrowck = true,
            |a| a.data.translated.options.mir = Some(charon_lib::options::MirLevel::Elaborated),
        ];
        for mutation in mutations {
            let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
            mutation(&mut artifact);
            assert!(decode(&serde_json::to_vec(&artifact).unwrap(), "trial.rs", SOURCE).is_err());
        }
    }
}
