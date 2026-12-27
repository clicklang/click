//! Target languages supported by Surface Click.

pub mod c;
pub(crate) mod compiler_process;
pub mod cpp;
pub(crate) mod envelope;
pub(crate) mod inputs;
pub mod interface;
pub(crate) mod portable_paths;
pub mod rust;

/// Render whole importer identifiers, counting each prefix hit before checking its boundary.
fn render_importer_names(
    text: &str,
    prefix: &str,
    resolve: impl Fn(&str) -> Option<String>,
    on_candidate: impl Fn(),
) -> String {
    render_identifiers(
        text,
        |rest| rest.find(prefix),
        on_candidate,
        |output, id| {
            let path = resolve(id)?;
            output.push_str(&path);
            Some(())
        },
    )
    .0
}

// Charge every candidate before testing its boundary. A renderer that
// declines an identifier leaves the output untouched.
fn render_identifiers(
    text: &str,
    find: impl Fn(&str) -> Option<usize>,
    on_candidate: impl Fn(),
    render: impl Fn(&mut String, &str) -> Option<()>,
) -> (String, bool) {
    let mut changed = false;
    let mut output = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = find(rest) {
        on_candidate();
        let preceded_by_identifier = rest[..start]
            .bytes()
            .last()
            .is_some_and(|byte| byte.is_ascii_alphanumeric() || byte == b'_');
        output.push_str(&rest[..start]);
        let candidate = &rest[start..];
        let end = candidate
            .bytes()
            .position(|byte| !(byte.is_ascii_alphanumeric() || byte == b'_'))
            .unwrap_or(candidate.len());
        let identifier = &candidate[..end];
        if !preceded_by_identifier && render(&mut output, identifier).is_some() {
            changed = true;
        } else {
            output.push_str(identifier);
        }
        rest = &candidate[end..];
    }
    output.push_str(rest);
    (output, changed)
}

/// The language a program's sources are written in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceLanguage {
    C,
    Cpp,
    Rust,
}

impl SourceLanguage {
    /// The language of the source a `verifying` clause names, by its
    /// extension.
    pub fn of_source_path(path: &str) -> Self {
        if path.ends_with(".rs") {
            Self::Rust
        } else if path.ends_with(".cpp") {
            Self::Cpp
        } else {
            Self::C
        }
    }

    /// The language of a file's `verifying` sources: Rust when any is a Rust
    /// source, since that decides which signature syntax the sidecar admits.
    pub fn of_sources<'p>(paths: impl IntoIterator<Item = &'p str>) -> Self {
        paths
            .into_iter()
            .map(Self::of_source_path)
            .max_by_key(|language| *language == Self::Rust)
            .unwrap_or(Self::C)
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::C => "C",
            Self::Cpp => "C++",
            Self::Rust => "Rust",
        }
    }
}

impl std::fmt::Display for SourceLanguage {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.name())
    }
}

/// Refuses to read a source as C when its name says it is C++. The two
/// languages give some of the same text different values, so C++ is read only
/// from a capture. A `.h` name belongs to both and is read as C.
pub fn check_not_cpp_name(path: &str) -> Result<(), String> {
    let extension = std::path::Path::new(path)
        .extension()
        .and_then(|extension| extension.to_str());
    match extension {
        Some("cpp" | "cc" | "cxx" | "hpp" | "hh" | "C" | "H") => Err(format!(
            "`{path}` is a C++ source, and Click reads C++ only from a capture; list it in a C++ unit of `{}` and run `click capture`",
            crate::project::FILE_NAME
        )),
        _ => Ok(()),
    }
}

/// Immutable compiler-owned inputs shared by the verification tools.
#[derive(Clone, Debug)]
pub enum PreparedProgram {
    Cpp(cpp::PreparedCppImport),
    /// Several sources of one C++ unit a sidecar verifies together.
    CppLinked(cpp::LinkedCppProgram),
    Rust(rust::PreparedRustImport),
}
impl PreparedProgram {
    pub fn prepare_execution(&self) -> Result<std::sync::Arc<PreparedExecution>, String> {
        match self {
            Self::Cpp(import) => import.prepared_execution(),
            Self::CppLinked(program) => program.prepared_execution(),
            Self::Rust(import) => import.prepared_execution(),
        }
    }

    /// The program's functions as `other` would hold them. A Rust crate's
    /// locals and literals name its source, so it is read as `other`'s source.
    pub fn execution_comparable_with(
        &self,
        other: &Self,
    ) -> Result<std::sync::Arc<PreparedExecution>, String> {
        match (self, other) {
            (Self::Rust(import), Self::Rust(other)) => {
                import.read_as(other.logical_source()).prepared_execution()
            }
            _ => self.prepare_execution(),
        }
    }

    /// The sources the program verifies, as the sidecar names them.
    pub fn logical_sources(&self) -> Vec<&str> {
        match self {
            Self::Cpp(p) => vec![p.logical_source()],
            Self::CppLinked(p) => p.logical_sources(),
            Self::Rust(p) => vec![p.logical_source()],
        }
    }
    /// The source a function of the program belongs to.
    pub fn source_of(&self, function: &str) -> &str {
        match self {
            Self::Cpp(p) => p.logical_source(),
            Self::CppLinked(p) => p.source_of(function).unwrap_or_default(),
            Self::Rust(p) => p.logical_source(),
        }
    }
    pub fn identity(&self) -> &str {
        match self {
            Self::Cpp(p) => p.identity(),
            Self::CppLinked(p) => p.identity(),
            Self::Rust(p) => p.identity(),
        }
    }
    pub fn language(&self) -> SourceLanguage {
        match self {
            Self::Cpp(_) | Self::CppLinked(_) => SourceLanguage::Cpp,
            Self::Rust(_) => SourceLanguage::Rust,
        }
    }
}
impl From<&PreparedProgram> for PreparedProgram {
    fn from(program: &PreparedProgram) -> Self {
        program.clone()
    }
}
impl From<cpp::PreparedCppImport> for PreparedProgram {
    fn from(import: cpp::PreparedCppImport) -> Self {
        Self::Cpp(import)
    }
}
impl From<&cpp::PreparedCppImport> for PreparedProgram {
    fn from(import: &cpp::PreparedCppImport) -> Self {
        Self::Cpp(import.clone())
    }
}
impl From<cpp::LinkedCppProgram> for PreparedProgram {
    fn from(program: cpp::LinkedCppProgram) -> Self {
        Self::CppLinked(program)
    }
}
impl From<rust::PreparedRustImport> for PreparedProgram {
    fn from(import: rust::PreparedRustImport) -> Self {
        Self::Rust(import)
    }
}
impl From<&rust::PreparedRustImport> for PreparedProgram {
    fn from(import: &rust::PreparedRustImport) -> Self {
        Self::Rust(import.clone())
    }
}

/// An import's lowered execution, computed on first use. Lowering depends
/// only on the import, so every session over the same import shares it.
#[derive(Debug, Default)]
pub(crate) struct ExecutionCache(std::sync::OnceLock<std::sync::Arc<PreparedExecution>>);

impl ExecutionCache {
    pub(crate) fn get_or_lower(
        &self,
        lower: impl FnOnce() -> Result<std::sync::Arc<PreparedExecution>, String>,
    ) -> Result<std::sync::Arc<PreparedExecution>, String> {
        if let Some(execution) = self.0.get() {
            return Ok(execution.clone());
        }
        let execution = lower()?;
        Ok(self.0.get_or_init(|| execution).clone())
    }
}

/// A frontend's checked execution and contract-facing metadata. Language-specific
/// interpretation is complete before the shared verifier consumes this package.
#[derive(Clone, Debug)]
pub struct PreparedExecution {
    pub functions: Vec<crate::languages::interface::ImportedFunction>,
    pub layouts: std::sync::Arc<
        std::collections::BTreeMap<String, crate::languages::interface::RecordLayout>,
    >,
    /// Click `extern` contracts the frontend supplies for library functions
    /// the program calls but does not define, parsed with the sidecar.
    pub library_contracts: String,
    /// The name of each `extern` function `library_contracts` declares: the
    /// library interfaces a verification that calls one relies on.
    pub library_models: std::collections::BTreeSet<String>,
    /// The layout name of each record whose source spelling differs from
    /// it, by that spelling: a C++ class template instance,
    /// `Stored<long long>`, is laid out as `Stored__long_long`.
    pub record_spellings: std::collections::BTreeMap<String, String>,
    /// The C++ path of each record whose layout name differs from it.
    pub cpp_record_paths: cpp::names::RecordPaths,
    /// The importer name of each C++ declaration named otherwise because
    /// another shares its path, as overloads do, by the name it has: a head
    /// at that path selects it by signature.
    pub overload_paths: std::collections::BTreeMap<String, String>,
    pub rust_types: rust::ValueTypes,
    /// The type parameters each function a Rust import defines or declares
    /// bounds by `Copy`, by its name.
    pub rust_copy_parameters:
        std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
    pub rust_binding_conversions: std::collections::BTreeSet<crate::kernel::RustObjectConversion>,
    pub cpp_binding_conversions: std::collections::BTreeSet<crate::kernel::CppObjectConversion>,
    /// The virtual methods each polymorphic C++ class declares, by its name;
    /// `None` when its capture was made before they were recorded.
    pub cpp_virtual_methods: std::collections::BTreeMap<String, Option<Vec<String>>>,
    /// The size and alignment the compiler gave each datatype the program
    /// holds, bound while the program is lowered and verified.
    pub value_layouts: crate::kernel::ValueLayouts,
}

/// `text` with every whole importer name it contains spelled as its source
/// language spells it: a Rust item by its path, `quad::walk`, and a C++
/// declaration as C++ names it, `Square::area`.
pub fn display_source_names(text: &str) -> std::borrow::Cow<'_, str> {
    let rendered = rust::names::display_rust_names(text);
    if let std::borrow::Cow::Owned(source) = rust::names::display_parameter_names(&rendered) {
        return std::borrow::Cow::Owned(cpp::names::display_cpp_names(&source).into_owned());
    }
    match rendered {
        std::borrow::Cow::Borrowed(text) => cpp::names::display_cpp_names(text),
        std::borrow::Cow::Owned(text) => {
            std::borrow::Cow::Owned(cpp::names::display_cpp_names(&text).into_owned())
        }
    }
}

/// The source spelling `name` stands for when it is a whole importer name.
pub fn source_display_name(name: &str) -> Option<String> {
    rust::names::rust_display_name(name).or_else(|| {
        if cpp::names::is_declaration_key(name) {
            return None;
        }
        cpp::names::cpp_display_name(name)
    })
}
