//! Linking several sources of one C++ unit into one program, for a sidecar
//! that verifies them together. Each source is exported and lowered on its
//! own; linking joins their lowered programs. A function one source only
//! declares, as an external interface, is bound to the source that defines
//! it, so a call into another translation unit is checked against the
//! contract the sidecar proves of its body. The one-definition rule is
//! checked, not assumed: two sources that define a function, or lay out a
//! record, differently are refused.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::PreparedCppImport;
use crate::languages::interface::ImportedFunction;
use crate::languages::{ExecutionCache, PreparedExecution};

/// Several sources of one C++ unit, verified together by one sidecar.
#[derive(Clone, Debug)]
pub struct LinkedCppProgram {
    inner: Arc<LinkedInner>,
}

#[derive(Debug)]
struct LinkedInner {
    sources: Vec<PreparedCppImport>,
    identity: String,
    execution: ExecutionCache,
}

impl LinkedCppProgram {
    /// The sources, each already named as the sidecar names it.
    pub(crate) fn new(sources: Vec<PreparedCppImport>) -> Self {
        let mut framed = Vec::new();
        for source in &sources {
            for part in [source.logical_source(), source.identity()] {
                framed.extend_from_slice(&(part.len() as u64).to_le_bytes());
                framed.extend_from_slice(part.as_bytes());
            }
        }
        Self {
            inner: Arc::new(LinkedInner {
                identity: crate::languages::inputs::hex_digest(&framed),
                sources,
                execution: ExecutionCache::default(),
            }),
        }
    }

    pub fn logical_sources(&self) -> Vec<&str> {
        self.inner
            .sources
            .iter()
            .map(PreparedCppImport::logical_source)
            .collect()
    }

    pub fn identity(&self) -> &str {
        &self.inner.identity
    }

    /// The source that defines `function`, or, when no linked source does,
    /// the first that declares it.
    pub(crate) fn source_of(&self, function: &str) -> Option<&str> {
        let mut declared = None;
        for source in &self.inner.sources {
            let Ok(execution) = source.prepared_execution() else {
                continue;
            };
            match execution
                .functions
                .iter()
                .find(|candidate| candidate.name() == function)
            {
                Some(found) if found.prelowered_kernel_function().is_some() => {
                    return Some(source.logical_source());
                }
                Some(_) if declared.is_none() => declared = Some(source.logical_source()),
                _ => {}
            }
        }
        declared
    }

    pub(crate) fn prepared_execution(&self) -> Result<Arc<PreparedExecution>, String> {
        self.inner.execution.get_or_lower(|| {
            let parts = self
                .inner
                .sources
                .iter()
                .map(|source| Ok((source.logical_source(), source.prepared_execution()?)))
                .collect::<Result<Vec<_>, String>>()?;
            Ok(Arc::new(link(
                &parts
                    .iter()
                    .map(|(source, execution)| (*source, execution.as_ref()))
                    .collect::<Vec<_>>(),
            )?))
        })
    }
}

/// Joins the lowered programs of `parts`, each named by its source. Work is
/// linear in the functions, layouts and contracts the parts hold.
fn link(parts: &[(&str, &PreparedExecution)]) -> Result<PreparedExecution, String> {
    let mut functions = Vec::<ImportedFunction>::new();
    let mut by_name = BTreeMap::<String, (usize, &str)>::new();
    let mut by_symbol = BTreeMap::<Arc<str>, (&ImportedFunction, &str)>::new();
    let mut layouts = BTreeMap::new();
    let mut layout_sources = BTreeMap::<&str, &str>::new();
    let mut record_spellings = BTreeMap::new();
    let mut record_paths = BTreeMap::<String, String>::new();
    let mut spelling_sources = BTreeMap::<&str, &str>::new();
    let mut contract_blocks = BTreeSet::new();
    let mut library_contracts = String::new();
    let mut library_models = BTreeSet::new();
    let mut overload_paths = BTreeMap::new();
    let mut cpp_binding_conversions = BTreeSet::new();
    let mut virtual_methods = BTreeMap::<&str, (&str, &Option<Vec<String>>)>::new();
    for (source, execution) in parts {
        for function in &execution.functions {
            crate::instrumentation::record_deterministic_work(1);
            let name = function.name().to_string();
            if let Some(symbol) = function.cpp_link_symbol() {
                let (other, first_source) = by_symbol
                    .entry(symbol.clone())
                    .or_insert((function, source));
                // An overloaded function's name depends on its source.
                if !other.shares_cpp_declaration(function) {
                    return Err(format!(
                        "the linker symbol `{symbol}` names both `{}`, declared in the C++ source `{first_source}`, and `{}`, declared in `{source}`; linking joins only declarations Clang gives one identity",
                        crate::languages::display_source_names(other.name()),
                        crate::languages::display_source_names(&name),
                    ));
                }
            }
            let Some(&(index, first_source)) = by_name.get(&name) else {
                by_name.insert(name, (functions.len(), source));
                functions.push(function.clone());
                continue;
            };
            let kept = &functions[index];
            let virtual_use = kept.has_cpp_virtual_call() || function.has_cpp_virtual_call();
            let display = crate::languages::display_source_names(&name).into_owned();
            match (
                kept.prelowered_kernel_function().is_some(),
                function.prelowered_kernel_function().is_some(),
            ) {
                // An inline definition in a shared header is the same body;
                // a read-only contract is required if any source's caller
                // observes it in an expression.
                (true, true) if kept.same_definition_apart_from_uses(function) => {
                    if function.requires_read_only_contract() {
                        functions[index] = functions[index].clone().with_read_only_contract(true);
                    }
                }
                (true, true) => {
                    return Err(format!(
                        "the C++ sources `{first_source}` and `{source}` define `{display}` differently"
                    ));
                }
                _ if kept.cpp_link_symbol().is_some() != function.cpp_link_symbol().is_some()
                    && kept.shares_cpp_declaration(function) =>
                {
                    let old = if kept.cpp_link_symbol().is_none() {
                        first_source
                    } else {
                        source
                    };
                    return Err(format!(
                        "the capture of the C++ source `{old}` does not record the linker symbol of `{display}`, which linked sources must agree on; run `click capture` again"
                    ));
                }
                _ if !kept.declares_same_cpp_function(function) => {
                    return Err(format!(
                        "the C++ sources `{first_source}` and `{source}` declare different functions named `{display}`: their linkage, parameter types or template signatures differ"
                    ));
                }
                _ if !kept.declares_same_interface(function) => {
                    return Err(format!(
                        "the C++ sources `{first_source}` and `{source}` declare `{display}` differently"
                    ));
                }
                // A definition binds another source's declaration of it.
                (false, true) => {
                    let observed = kept.requires_read_only_contract();
                    functions[index] = function.clone();
                    if observed {
                        functions[index] = functions[index].clone().with_read_only_contract(true);
                    }
                    by_name.insert(name, (index, source));
                }
                (true, false) => {
                    if function.requires_read_only_contract() {
                        functions[index] = functions[index].clone().with_read_only_contract(true);
                    }
                }
                (false, false) => {
                    if function.requires_read_only_contract() {
                        functions[index] = functions[index].clone().with_read_only_contract(true);
                    }
                }
            }
            if virtual_use && !functions[index].has_cpp_virtual_call() {
                functions[index] = functions[index].clone().with_cpp_virtual_call();
            }
        }
        for (name, layout) in execution.layouts.iter() {
            crate::instrumentation::record_deterministic_work(1);
            // A name two sources give to different records prints as it is.
            let path = execution.cpp_record_paths.get(name).unwrap_or(name);
            record_paths
                .entry(name.clone())
                .and_modify(|kept| {
                    if kept != path {
                        kept.clone_from(name);
                    }
                })
                .or_insert_with(|| path.clone());
            if let Some(kept) = layouts.get(name) {
                if kept != layout {
                    let display = &record_paths[name];
                    return Err(format!(
                        "the C++ sources `{}` and `{source}` lay out record `{display}` differently",
                        layout_sources[name.as_str()]
                    ));
                }
                continue;
            }
            layouts.insert(name.clone(), layout.clone());
            layout_sources.insert(name, source);
        }
        // A call one source makes on an object another makes runs the method
        // the object's class has there, so both must declare the same ones.
        for (name, methods) in &execution.cpp_virtual_methods {
            crate::instrumentation::record_deterministic_work(
                1 + methods.as_ref().map_or(0, Vec::len),
            );
            let Some((first_source, kept)) = virtual_methods.get(name.as_str()) else {
                virtual_methods.insert(name, (source, methods));
                continue;
            };
            let display = || crate::languages::display_source_names(name).into_owned();
            if kept.is_none() || methods.is_none() {
                let old = if kept.is_none() { first_source } else { source };
                return Err(format!(
                    "the capture of the C++ source `{old}` does not list the virtual methods of \
                     `{}`, which linked sources must agree on; run `click capture` again",
                    display()
                ));
            }
            if *kept != methods {
                return Err(format!(
                    "the C++ sources `{first_source}` and `{source}` declare the virtual methods \
                     of `{}` differently",
                    display()
                ));
            }
        }
        for (spelling, name) in &execution.record_spellings {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(kept) = record_spellings.get(spelling) {
                if kept != name {
                    return Err(format!(
                        "the C++ sources `{}` and `{source}` name record `{spelling}` differently",
                        spelling_sources[spelling.as_str()]
                    ));
                }
                continue;
            }
            record_spellings.insert(spelling.clone(), name.clone());
            spelling_sources.insert(spelling, source);
        }
        // Each library contract is one `extern` declaration or library
        // template; two sources reaching the same library function supply
        // the same one.
        for block in contract_blocks_of(&execution.library_contracts) {
            crate::instrumentation::record_deterministic_work(1);
            if contract_blocks.insert(block.to_string()) {
                library_contracts.push_str(block);
            }
        }
        library_models.extend(execution.library_models.iter().cloned());
        cpp_binding_conversions.extend(execution.cpp_binding_conversions.iter().cloned());
        overload_paths.extend(
            execution
                .overload_paths
                .iter()
                .map(|(name, path)| (name.clone(), path.clone())),
        );
    }
    record_paths.retain(|name, path| name != path);
    Ok(PreparedExecution {
        value_layouts: Default::default(),
        functions,
        layouts: std::sync::Arc::new(layouts),
        library_contracts,
        library_models,
        record_spellings,
        cpp_record_paths: Arc::new(record_paths),
        overload_paths,
        rust_types: Default::default(),
        rust_copy_parameters: Default::default(),
        rust_binding_conversions: Default::default(),
        cpp_binding_conversions,
        // Compared above, and read only from each source.
        cpp_virtual_methods: Default::default(),
    })
}

/// The declarations of a library contract text, each with its own lines:
/// every declaration starts a line, with `extern ` or, for a library
/// template, `template<`.
fn contract_blocks_of(text: &str) -> Vec<&str> {
    let mut starts = std::iter::once(0)
        .chain(text.match_indices('\n').map(|(index, _)| index + 1))
        .filter(|index| {
            text[*index..].starts_with("extern ") || text[*index..].starts_with("template<")
        })
        .collect::<Vec<_>>();
    if starts.first() != Some(&0) {
        starts.insert(0, 0);
    }
    starts
        .iter()
        .zip(starts.iter().skip(1).chain(std::iter::once(&text.len())))
        .map(|(start, end)| &text[*start..*end])
        .filter(|block| !block.trim().is_empty())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A definition stands for another source's declaration only when Clang
    /// identifies both as one function. A `static` function, `extern "C"` and
    /// `long` for `long long` each give another identity under the same name;
    /// an ABI tag or another template's signature gives another symbol.
    #[test]
    fn a_definition_joins_only_a_declaration_of_its_own_identity() {
        use crate::languages::PreparedProgram;
        use crate::project::{Project, UnitSelection};

        let root = crate::workspace_root().join("examples/multifile-cpp");
        let project = Project::load(&root.join(crate::project::FILE_NAME)).unwrap();
        let load = |name: &str| {
            let source = (name.to_string(), Some(root.join(name)));
            let Some(UnitSelection::Program(PreparedProgram::Cpp(import))) =
                project.prepared_sources(&[source]).unwrap()
            else {
                panic!("expected the translation unit `{name}`");
            };
            import.prepared_execution().unwrap().as_ref().clone()
        };
        let client = load("client.cpp");
        let counter = load("counter.cpp");
        let joined = counter
            .functions
            .iter()
            .position(|function| {
                function.prelowered_kernel_function().is_some()
                    && client.functions.iter().any(|declared| {
                        declared.name() == function.name()
                            && declared.prelowered_kernel_function().is_none()
                    })
            })
            .expect("`counter.cpp` defines a function `client.cpp` declares");
        let name = counter.functions[joined].name().to_string();
        let declared = client
            .functions
            .iter()
            .position(|function| function.name() == name)
            .unwrap();
        let symbol = |symbol: Option<&str>| symbol.map(Arc::<str>::from);
        let refusal = |declaration: &str, defining: Option<&str>| {
            let (mut client, mut counter) = (client.clone(), counter.clone());
            client.functions[declared].cpp_declaration = symbol(Some("c:@F@one"));
            client.functions[declared].cpp_link_symbol = symbol(Some("_Z3onev"));
            counter.functions[joined].cpp_declaration = symbol(Some(declaration));
            counter.functions[joined].cpp_link_symbol = symbol(defining);
            link(&[("client.cpp", &client), ("counter.cpp", &counter)]).err()
        };
        assert_eq!(refusal("c:@F@one", Some("_Z3onev")), None);
        for (declaration, defining, message) in [
            (
                "c:counter.cpp@F@one",
                None,
                "declare different functions named",
            ),
            (
                "c:@F@one",
                Some("_Z3oneB1zv"),
                "declare different functions named",
            ),
            // A capture made before symbols were recorded.
            ("c:@F@one", None, "run `click capture` again"),
        ] {
            let error = refusal(declaration, defining).unwrap();
            assert!(error.contains(message), "{error}");
        }

        // `extern "C" int _Z3onev()` takes the symbol of `int one()`.
        let mut renamed = counter.clone();
        renamed.functions[joined].cpp_link_symbol = symbol(Some("_Z3onev"));
        let mut declaring = client.clone();
        let other = declaring
            .functions
            .iter()
            .position(|function| function.name() != name)
            .unwrap();
        declaring.functions[other].cpp_link_symbol = symbol(Some("_Z3onev"));
        let error = link(&[("counter.cpp", &renamed), ("client.cpp", &declaring)])
            .err()
            .unwrap();
        assert!(
            error.contains("the linker symbol `_Z3onev` names both"),
            "{error}"
        );
    }

    /// A capture made before virtual methods were recorded still links,
    /// unless another source has the same polymorphic class.
    #[test]
    fn a_capture_without_virtual_methods_links_only_a_class_of_its_own() {
        let execution = |class: &str, methods: Option<&[&str]>| PreparedExecution {
            value_layouts: Default::default(),
            functions: Vec::new(),
            layouts: Default::default(),
            library_contracts: String::new(),
            library_models: Default::default(),
            record_spellings: Default::default(),
            cpp_record_paths: Default::default(),
            overload_paths: Default::default(),
            rust_types: Default::default(),
            rust_copy_parameters: Default::default(),
            rust_binding_conversions: Default::default(),
            cpp_binding_conversions: Default::default(),
            cpp_virtual_methods: BTreeMap::from([(
                class.to_string(),
                methods.map(|methods| methods.iter().map(|text| text.to_string()).collect()),
            )]),
        };
        let listed = execution("A", Some(&["virtual int m() const"]));
        let other = execution("A", Some(&["virtual int n() const"]));
        let old = execution("A", None);
        let old_apart = execution("B", None);
        let refusal = |second: &PreparedExecution, first: &PreparedExecution| {
            link(&[("first.cpp", first), ("second.cpp", second)]).err()
        };
        assert_eq!(refusal(&listed, &listed), None);
        assert_eq!(refusal(&old_apart, &listed), None);
        for (first, second, old) in [
            (&old, &listed, "first.cpp"),
            (&listed, &old, "second.cpp"),
            (&old, &old, "first.cpp"),
        ] {
            let refusal = refusal(second, first).unwrap();
            assert!(
                refusal.contains(&format!("the capture of the C++ source `{old}`"))
                    && refusal.contains("run `click capture` again"),
                "{refusal}"
            );
        }
        assert!(refusal(&other, &listed).unwrap().contains("differently"));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/languages/cpp/link/tests.rs");
}
