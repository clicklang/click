use super::scalar::{Scalar, ScalarKind, same_scalar_type, same_unqualified_integer_type};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};

// Validation follows lexical scopes. A child owns only its declarations and
// borrows its parent; entering a scope never copies or scans outer places.
#[derive(Default)]
struct ValidationPlaces<'a> {
    parent: Option<&'a ValidationPlaces<'a>>,
    declarations: BTreeMap<String, (String, CppType)>,
    names: BTreeSet<String>,
}

impl<'a> ValidationPlaces<'a> {
    fn new() -> Self {
        Self::default()
    }

    fn child(&self) -> ValidationPlaces<'_> {
        ValidationPlaces {
            parent: Some(self),
            ..ValidationPlaces::default()
        }
    }

    fn get(&self, id: &str) -> Option<&(String, CppType)> {
        self.declarations
            .get(id)
            .or_else(|| self.parent.and_then(|parent| parent.get(id)))
    }

    fn contains_key(&self, id: &str) -> bool {
        self.get(id).is_some()
    }

    fn contains_name(&self, name: &str) -> bool {
        self.names.contains(name) || self.parent.is_some_and(|parent| parent.contains_name(name))
    }

    fn insert_name(&mut self, name: String) -> bool {
        if self.contains_name(&name) {
            return false;
        }
        self.names.insert(name)
    }

    fn insert(&mut self, id: String, place: (String, CppType)) -> Result<(), ()> {
        // Duplicate identities are errors; do not hide an outer declaration.
        if self.contains_key(&id) {
            return Err(());
        }
        self.declarations.insert(id, place);
        Ok(())
    }
}

pub(crate) const MAX_PREPROCESSOR_FILES: usize = 4096;
pub(crate) const LANGUAGE: &str = "c++";
pub(crate) const STANDARD: &str = "c++20";
pub(crate) const TARGET: &str = "x86_64-unknown-linux-gnu";

/// The pinned C++ front end: the exporter's own version, the Clang it links,
/// and the artifact schema it emits. `scripts/build-cpp-exporter.sh` compiles
/// the same file into the exporter, so both sides read one definition.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct FrontendProfile {
    pub(crate) exporter_version: String,
    pub(crate) clang_version: String,
    pub(crate) artifact_schema: u32,
}

/// The front-end identity a C++ lock records: the SHA-256 of the pinned
/// profile, as the Rust front end records its pinned Charon profile.
pub(crate) fn frontend_profile_identity() -> String {
    let profile = frontend_profile();
    let canonical = serde_json::json!({
        "artifact_schema": profile.artifact_schema,
        "clang_version": profile.clang_version,
        "exporter_version": profile.exporter_version,
    });
    crate::languages::inputs::hex_digest(canonical.to_string().as_bytes())
}

pub(crate) fn frontend_profile() -> &'static FrontendProfile {
    static PROFILE: std::sync::OnceLock<FrontendProfile> = std::sync::OnceLock::new();
    PROFILE.get_or_init(|| {
        serde_json::from_str(include_str!("frontend-profile.json"))
            .expect("the C++ front-end profile is valid JSON")
    })
}

/// The identity line the pinned exporter prints for `--identity`.
pub(crate) fn expected_exporter_identity_prefix() -> String {
    let profile = frontend_profile();
    format!(
        "click-cpp-exporter {}; schema {}; clang ",
        profile.exporter_version, profile.artifact_schema
    )
}

/// Check what an exporter reported for `--identity` against the pin.
pub(crate) fn check_exporter_identity(reported: &str) -> Result<(), String> {
    let profile = frontend_profile();
    let reported = reported.trim();
    let expected = expected_exporter_identity_prefix();
    let matches = reported
        .strip_prefix(&expected)
        .is_some_and(|clang| clang.contains(&profile.clang_version));
    if matches {
        return Ok(());
    }
    Err(format!(
        "C++ exporter version mismatch; expected click-cpp-exporter {} (schema {}, Clang {}), got {:?}",
        profile.exporter_version,
        profile.artifact_schema,
        profile.clang_version,
        reported.chars().take(160).collect::<String>()
    ))
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppExport {
    pub schema: u32,
    pub language: String,
    pub profile: CppProfile,
    pub exception_behavior: CppExceptionBehavior,
    pub logical_source: String,
    pub dependencies: Vec<String>,
    pub preprocessor_files: Vec<CppPreprocessorFile>,
    pub constants: Vec<CppConstant>,
    pub records: Vec<CppRecord>,
    /// The selected functions, in selection order.
    pub functions: Vec<CppFunction>,
    pub reachable_functions: Vec<CppFunction>,
}

/// An explicitly assumed external contract, not a verified implementation.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppLibraryAssertion {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub literal_constructor: Option<CppLiteralConstructor>,
    pub kind: CppLibraryAssertionKind,
    pub function: String,
    pub header: String,
    pub sha256: String,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CppLibraryAssertionKind {
    CheckedBooleanStatement,
    CheckedBooleanStatementWithConstevalMetadata,
    CheckedBooleanStatementWithLiteralMetadata,
    OpaqueExceptionConstructor,
}

/// Assumes defined, normally returning construction from a narrow string literal,
/// with no caller-visible memory effects. Does not verify the implementation.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppLiteralConstructor {
    pub function: String,
    pub header: String,
    pub sha256: String,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppLiteralMetadata {
    pub constructor: CppLiteralConstructor,
    pub declaration_file: String,
    pub record: String,
    pub record_type: String,
    pub literal: String,
    pub binding: CppLiteralMetadataBinding,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CppLiteralMetadataBinding {
    Value,
    ConstReference,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppLibraryMetadata {
    Consteval(CppConstevalMetadata),
    Literal(CppLiteralMetadata),
}

impl CppLibraryMetadata {
    pub(crate) fn declaration_file(&self) -> &str {
        match self {
            Self::Consteval(metadata) => &metadata.declaration_file,
            Self::Literal(metadata) => &metadata.declaration_file,
        }
    }

    fn validate(&self, contract: &CppLibraryAssertion) -> Result<(), String> {
        match self {
            Self::Consteval(metadata) => metadata.validate(),
            Self::Literal(metadata) => {
                if contract.kind
                    != CppLibraryAssertionKind::CheckedBooleanStatementWithLiteralMetadata
                    || contract.literal_constructor.as_ref() != Some(&metadata.constructor)
                    || !metadata
                        .record
                        .split("::")
                        .all(super::import::is_identifier)
                    || metadata.record.len() > 256
                    || metadata.constructor.function
                        != format!(
                            "{}::{}",
                            metadata.record,
                            metadata.record.rsplit("::").next().unwrap_or_default()
                        )
                    || !valid_metadata_file(&metadata.declaration_file)
                    || metadata.record_type.is_empty()
                    || metadata.record_type.len() > 1024
                    || !metadata.record_type.is_ascii()
                    || metadata.record_type.as_bytes().contains(&0)
                    || metadata.literal.len() > 4096
                    || !metadata.literal.is_ascii()
                    || metadata.literal.as_bytes().contains(&0)
                {
                    return Err("invalid C++ literal metadata contract or origin".into());
                }
                Ok(())
            }
        }
    }
}

fn valid_metadata_file(file: &str) -> bool {
    Path::new(file).is_absolute() && file.len() <= 4096 && !file.as_bytes().contains(&0)
}

/// Forced compile-time metadata; no runtime call or nontrivial cleanup is erased.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppConstevalMetadata {
    pub function: String,
    pub declaration_file: String,
}

impl CppConstevalMetadata {
    pub(crate) fn validate(&self) -> Result<(), String> {
        if !self.function.split("::").all(super::import::is_identifier)
            || self.function.len() > 256
            || !valid_metadata_file(&self.declaration_file)
        {
            return Err("invalid C++ consteval metadata origin".into());
        }
        Ok(())
    }
}

pub(super) fn validate_library_assertion_metadata(
    contract: &CppLibraryAssertion,
    metadata: &[CppLibraryMetadata],
    specialization: &Option<String>,
) -> Result<(), String> {
    contract.validate()?;
    if contract.kind == CppLibraryAssertionKind::OpaqueExceptionConstructor
        || metadata.len() > 8
        || specialization
            .as_ref()
            .is_some_and(|name| name.len() > 512 || !super::import::is_identifier(name))
        || (contract.kind == CppLibraryAssertionKind::CheckedBooleanStatement
            && (!metadata.is_empty() || specialization.is_some()))
    {
        return Err(
            "C++ library assertion metadata does not match its declared contract kind".into(),
        );
    }
    for argument in metadata {
        argument.validate(contract)?;
    }
    Ok(())
}

pub(super) const IOS_FAILURE_CONSTRUCTOR: &str = "std::ios_base::failure::failure";

impl CppLibraryAssertion {
    pub(crate) fn pins(&self) -> impl Iterator<Item = (&str, &str, &str)> {
        std::iter::once((
            self.function.as_str(),
            self.header.as_str(),
            self.sha256.as_str(),
        ))
        .chain(self.literal_constructor.iter().map(|pin| {
            (
                pin.function.as_str(),
                pin.header.as_str(),
                pin.sha256.as_str(),
            )
        }))
    }

    pub(crate) fn validate(&self) -> Result<(), String> {
        if self.kind == CppLibraryAssertionKind::OpaqueExceptionConstructor
            && self.function != IOS_FAILURE_CONSTRUCTOR
        {
            return Err("only the pinned std::ios_base::failure constructor is supported".into());
        }
        if (self.kind == CppLibraryAssertionKind::CheckedBooleanStatementWithLiteralMetadata)
            != self.literal_constructor.is_some()
        {
            return Err(
                "C++ literal metadata requires its own constructor contract and kind".into(),
            );
        }
        for (function, header, sha256) in self.pins() {
            if !function.split("::").all(super::import::is_identifier)
                || function.len() > 256
                || !valid_relative_source_path(header)
                || header.len() > 1024
                || header
                    .split('/')
                    .any(|part| part.is_empty() || part == "." || part == "..")
                || sha256.len() != 64
                || !sha256
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            {
                return Err("invalid C++ assumed library assertion or constructor contract".into());
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppPreprocessorFile {
    pub accessed_path: String,
    pub canonical_path: String,
}

#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CppExceptionBehavior {
    #[default]
    NormalOnly,
    ScalarInt32,
    IosFailure,
    Typed,
}

impl CppExceptionBehavior {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::NormalOnly => "normal_only",
            Self::ScalarInt32 => "scalar_int32",
            Self::IosFailure => "ios_failure",
            Self::Typed => "typed",
        }
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppRecord {
    pub declaration_id: String,
    pub name: String,
    /// Its C++ path, `["Stored<long long>"]`, as a sidecar writes it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<String>,
    #[serde(default, skip_serializing_if = "record_dimension_is_absent")]
    pub size_bytes: u32,
    #[serde(default, skip_serializing_if = "record_dimension_is_absent")]
    pub alignment_bytes: u32,
    pub fields: Vec<CppField>,
    /// Nominal standard-byte arguments, including those absent from fields.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub byte_template_arguments: Vec<CppByteTemplateArgument>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base: Option<CppBase>,
    /// A polymorphic class: its leading bytes hold the vtable pointer,
    /// which no field names and nothing but dispatch reads.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub polymorphic: bool,
    pub destructor: Option<CppFunctionReference>,
    pub span: CppSpan,
}

fn record_dimension_is_absent(dimension: &u32) -> bool {
    *dimension == 0
}

impl CppRecord {
    pub(super) fn is_layout_free(&self) -> bool {
        self.size_bytes == 0 && self.alignment_bytes == 0
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppByteTemplateArgument {
    pub index: u32,
    pub value_type: CppType,
}

/// A distinct public, non-virtual base subobject, never a copied field list.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppBase {
    pub value_type: CppType,
    pub offset_bytes: u32,
    pub size_bytes: u32,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppField {
    pub declaration_id: String,
    pub name: String,
    pub value_type: CppType,
    pub offset_bytes: u32,
    pub size_bytes: u32,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppProfile {
    pub frontend: String,
    pub frontend_version: String,
    pub standard: String,
    pub target: String,
    pub exceptions: bool,
    pub rtti: bool,
    pub compilation_directory: String,
    pub compilation_file: String,
    pub compilation_command: Vec<String>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppFunction {
    pub declaration_id: String,
    pub name: String,
    /// Its C++ path, `["Square", "area"]`, as a sidecar writes it, which
    /// names it in a proof (`super::names::path_name`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<String>,
    pub function_kind: CppFunctionKind,
    pub return_type: CppType,
    pub parameters: Vec<CppPlace>,
    pub declared_noexcept: bool,
    /// Canonical C++ parameter types, retaining overload distinctions.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameter_type_spellings: Option<Vec<String>>,
    /// A lambda's call operator's leading parameters that are its by-copy
    /// captures; zero for any other function.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub closure_captures: usize,
    pub span: CppSpan,
    pub body: Vec<CppStatement>,
    /// Present for a function declared in a system header under the
    /// axiomatic standard-library boundary: the body is not exported, and
    /// Click supplies the contract the call is checked against.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub axiom: Option<CppAxiom>,
    /// A project function this translation unit declares but does not
    /// define: its definition is in another translation unit. Only its
    /// interface is exported, and a call is checked against its contract.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub external: bool,
    /// Present for a virtual method: a call through it is checked against
    /// its contract, which each of its overrides must refine.
    #[serde(default, rename = "virtual", skip_serializing_if = "Option::is_none")]
    pub virtual_method: Option<CppVirtual>,
    /// Present for a method of a generic class template's instance,
    /// `Stack<int>::push`: the template's method at abstract type
    /// arguments, `Stack<T>::push`, which is verified once for every type
    /// argument. The instance has no body of its own.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generic_instance: Option<CppFunctionReference>,
}

/// A virtual method's place in dispatch.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppVirtual {
    /// A pure virtual method has no body: it is only its interface.
    pub pure: bool,
    /// The methods this one overrides.
    pub overrides: Vec<CppFunctionReference>,
    /// The methods of the source that override this one, which a call
    /// through it may reach.
    pub overridden_by: Vec<CppFunctionReference>,
}

impl CppFunction {
    /// The implicit object parameter exported with the declaration's `@this` identity.
    pub(super) fn receiver(&self) -> Option<&CppPlace> {
        if matches!(
            self.function_kind,
            CppFunctionKind::Free | CppFunctionKind::StaticMethod { .. }
        ) {
            return None;
        }
        self.parameters.first().filter(|parameter| {
            parameter
                .declaration_id
                .strip_prefix(self.declaration_id.as_str())
                == Some("@this")
        })
    }

    /// Whether the function is only an interface, checked against its
    /// contract: a standard-library axiom or an external project function.
    pub(crate) fn is_interface_only(&self) -> bool {
        self.axiom.is_some() || self.external
    }

    pub(super) fn has_nonthrowing_interface(&self) -> bool {
        self.declared_noexcept
            || self
                .axiom
                .as_ref()
                .is_some_and(super::standard_library::has_nonthrowing_contract)
    }

    pub(crate) fn is_pure_virtual(&self) -> bool {
        self.virtual_method
            .as_ref()
            .is_some_and(|method| method.pure)
    }
}

fn is_zero(count: &usize) -> bool {
    *count == 0
}

/// The standard interface an axiomatic function is keyed on.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppAxiom {
    pub qualified_name: String,
    pub signature: String,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppFunctionKind {
    Free,
    StaticMethod {
        record_declaration_id: String,
        record_name: String,
    },
    Constructor {
        record_declaration_id: String,
        record_name: String,
    },
    Destructor {
        record_declaration_id: String,
        record_name: String,
    },
    Method {
        record_declaration_id: String,
        record_name: String,
        is_const: bool,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppType {
    Void,
    ConstVoid,
    Boolean {
        bits: u32,
        is_const: bool,
    },
    Integer {
        bits: u32,
        signed: bool,
        is_const: bool,
        source_aliases: Vec<CppTypeAlias>,
    },
    /// A nominal C++ scalar, with native uint8 values at the contract boundary.
    Enumeration {
        declaration_id: String,
        name: String,
        is_scoped: bool,
        is_fixed: bool,
        underlying_type: Box<CppType>,
        is_const: bool,
        span: CppSpan,
    },
    LvalueReference {
        pointee: Box<CppType>,
    },
    Pointer {
        pointee: Box<CppType>,
    },
    Record {
        declaration_id: String,
        name: String,
        is_const: bool,
    },
    /// A fixed-length array of a native element, admitted only as a record
    /// field, such as `std::array`'s `_M_elems`.
    Array {
        element: Box<CppType>,
        length: u32,
    },
    /// A noexcept function signature. Callable values are pointers to one.
    Function {
        return_type: Box<CppType>,
        parameters: Vec<CppType>,
    },
    /// A generic class template's abstract type argument, named for the
    /// parameter it stands for, `T`: a value of it is only copied.
    Parameter {
        name: String,
        is_const: bool,
    },
}
impl CppType {
    pub(super) fn ptr(self) -> Self {
        Self::Pointer {
            pointee: Box::new(self),
        }
    }

    pub(super) fn callback(&self) -> Option<(&Self, &[Self])> {
        let Self::Pointer { pointee } = self else {
            return None;
        };
        let Self::Function {
            return_type,
            parameters,
        } = pointee.as_ref()
        else {
            return None;
        };
        Some((return_type, parameters))
    }

    pub(super) fn is_function_pointer(&self) -> bool {
        self.callback().is_some()
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppTypeAlias {
    pub declaration_id: String,
    pub name: String,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppConstant {
    pub declaration_id: String,
    pub name: String,
    pub value_type: CppType,
    pub initializer: CppExpression,
    pub evaluated_value: String,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppConstantReference {
    pub declaration_id: String,
    pub name: String,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppPlace {
    pub declaration_id: String,
    /// Written spelling, empty for an unnamed standard-library parameter.
    pub name: String,
    pub value_type: CppType,
    pub span: CppSpan,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CppBinaryOperator {
    Add,
    Subtract,
    Divide,
    Remainder,
    LessThan,
    GreaterThan,
    Equal,
    NotEqual,
    Multiply,
    LessEqual,
    GreaterEqual,
    LogicalAnd,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CppCompoundAssignment {
    Add,
    Subtract,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppExpression {
    /// The compiler primitive evaluated in a selected runtime function body.
    RuntimeConstantEvaluation {
        value_type: CppType,
        span: CppSpan,
    },
    LogicalNot {
        value: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    /// A modular call whose contract must provide only read-only authority.
    ObserverCall {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        returned_member: Option<Box<CppReturnedMember>>,
        /// Read the scalar at the address returned by this call.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        reference_load: Option<Box<CppType>>,
        span: CppSpan,
    },
    IntegerLiteral {
        value: String,
        value_type: CppType,
        span: CppSpan,
    },
    NullPointer {
        value_type: CppType,
        span: CppSpan,
    },
    CompilerConstant {
        value: String,
        value_type: CppType,
        span: CppSpan,
    },
    ConstantReference {
        constant: CppConstantReference,
        value_type: CppType,
        span: CppSpan,
    },
    Load {
        place: CppPlaceReference,
        value_type: CppType,
        span: CppSpan,
    },
    AddressOf {
        place: CppPlaceReference,
        value_type: CppType,
        span: CppSpan,
    },
    /// Bind an lvalue reference to an address without reading its referent.
    ReferenceBinding {
        address: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    Dereference {
        pointer: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    MemberLoad {
        object: CppPlaceReference,
        field: CppFieldReference,
        value_type: CppType,
        span: CppSpan,
    },
    IntegralCast {
        value: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    /// An explicit numeric conversion involving an admitted scoped enum.
    EnumCast {
        value: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    /// Add native pointee const, preserving element identity and address.
    PointerQualification {
        value: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    VoidPointerCast {
        value: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    /// Explicit object-pointer reinterpretation to the authenticated byte type.
    BytePointerCast {
        value: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    Binary {
        operator: CppBinaryOperator,
        left: Box<CppExpression>,
        right: Box<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
    /// `&f`, or `f` decayed to a pointer: the address of a reachable
    /// function, of function-pointer type.
    FunctionAddress {
        function: CppFunctionReference,
        value_type: CppType,
        span: CppSpan,
    },
    /// A lambda passed for a `std::function`, made from the values it
    /// captures by copy: a callable value whose contract is the lambda's own,
    /// fixed to those values. Only a call argument.
    ClosureInstance {
        function: CppFunctionReference,
        captures: Vec<CppExpression>,
        value_type: CppType,
        span: CppSpan,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppPlaceReference {
    /// Ordered field and nominal base edges from the complete root object.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub projections: Vec<CppProjection>,
    pub declaration_id: String,
    pub name: String,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppFunctionReference {
    pub declaration_id: String,
    pub name: String,
    pub span: CppSpan,
    /// A call through a function-pointer parameter or local: the
    /// declaration and name are that variable's, and the function called is
    /// whichever one it holds.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub through_pointer: bool,
    /// A qualified call of a virtual method, `shape.Square::area()`: it runs
    /// that method and does not dispatch.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub qualified: bool,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppFieldReference {
    pub record_declaration_id: String,
    pub declaration_id: String,
    pub name: String,
    pub span: CppSpan,
}

/// A direct field read through the address yielded by an observer.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppReturnedMember {
    pub reference_type: CppType,
    pub field: CppFieldReference,
}

/// Preserve the original field-reference encoding; a base edge has a distinct
/// wrapper and identifies both the derived owner and the nominal base target.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum CppProjection {
    Field(CppFieldReference),
    Base { base: CppBaseReference },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppBaseReference {
    pub record_declaration_id: String,
    pub base_declaration_id: String,
    pub base_name: String,
    pub span: CppSpan,
    /// The conversion's last edge yields a `const` base, as a `const Shape&`
    /// argument does: the object is lent without the right to change it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_const: bool,
}

impl CppProjection {
    fn span(&self) -> &CppSpan {
        match self {
            Self::Field(field) => &field.span,
            Self::Base { base } => &base.span,
        }
    }
    pub(super) fn as_ref(&self) -> ProjectionRef<'_> {
        self.into()
    }
}

#[derive(Clone, Copy)]
pub(super) enum ProjectionRef<'a> {
    Field(&'a CppFieldReference),
    Base(&'a CppBaseReference),
}
impl<'a> From<&'a CppProjection> for ProjectionRef<'a> {
    fn from(value: &'a CppProjection) -> Self {
        match value {
            CppProjection::Field(field) => Self::Field(field),
            CppProjection::Base { base } => Self::Base(base),
        }
    }
}
impl<'a> From<&'a CppFieldReference> for ProjectionRef<'a> {
    fn from(value: &'a CppFieldReference) -> Self {
        Self::Field(value)
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppFieldInitializer {
    pub field: CppFieldReference,
    pub value: CppExpression,
    pub span: CppSpan,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppCleanup {
    Destructor {
        object: CppPlaceReference,
        callee: CppFunctionReference,
        span: CppSpan,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppCallArgument {
    Value {
        value: CppExpression,
    },
    Reference {
        place: CppPlaceReference,
    },
    /// Clang resolved a trivial copy construction of a by-value parameter.
    RecordCopy {
        place: CppPlaceReference,
        value_type: CppType,
        span: CppSpan,
    },
    Call {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        span: CppSpan,
    },
    /// A resolved constructor for a trivially destructible by-value argument.
    Construct {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        span: CppSpan,
        /// Bind the parameter to the object initialized by an opaque copy contract.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        opaque_copy: bool,
    },
}

/// A pure condition retains its existing expression encoding. A call is a
/// separate effectful operation, evaluated exactly once before either arm.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum CppCondition {
    Expression(CppExpression),
    Call { call: CppConditionCall },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppConditionCall {
    pub callee: CppFunctionReference,
    pub arguments: Vec<CppCallArgument>,
    pub value_type: CppType,
    pub span: CppSpan,
}

impl From<CppExpression> for CppCondition {
    fn from(value: CppExpression) -> Self {
        Self::Expression(value)
    }
}

impl CppCondition {
    pub(crate) fn value_type(&self) -> &CppType {
        match self {
            Self::Expression(value) => value.value_type(),
            Self::Call { call } => &call.value_type,
        }
    }

    fn constant_boolean(&self) -> Option<bool> {
        match self {
            Self::Expression(value) => value.constant_boolean(),
            Self::Call { .. } => None,
        }
    }

    fn validate(
        &self,
        places: &ValidationPlaces<'_>,
        records: &RecordIndex<'_>,
        logical_source: &str,
    ) -> Result<(), String> {
        match self {
            Self::Expression(value) => value.validate(places, records, logical_source),
            Self::Call { call } => {
                require_bool(&call.value_type, false, "if condition call")?;
                validate_call(
                    &call.callee,
                    &call.arguments,
                    &call.span,
                    places,
                    records,
                    logical_source,
                )
            }
        }
    }

    fn validate_constant_references(
        &self,
        logical_source: &str,
        constants: &BTreeMap<String, &CppConstant>,
        referenced_constants: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        match self {
            Self::Expression(value) => {
                value.validate_constant_references(logical_source, constants, referenced_constants)
            }
            Self::Call { call } => {
                for argument in &call.arguments {
                    argument.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                Ok(())
            }
        }
    }
}

/// Ordered inner-to-outer conversions of an already captured scalar result.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppScalarConversion {
    pub cast_kind: CppScalarCastKind,
    pub explicit: bool,
    pub source_type: CppType,
    pub value_type: CppType,
    pub span: CppSpan,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CppScalarCastKind {
    NoOp,
    PointerQualification,
    IntegralCast,
    IntegralToEnumeration,
    IntegralToBoolean,
    BooleanToSignedIntegral,
    BytePointerCast,
    /// Lvalue-to-rvalue conversion of a returned native reference: the call
    /// yields the referent's address, and the conversion reads it.
    ReferenceLoad,
}

fn validate_reference_load(reference_type: &CppType, value_type: &CppType) -> Result<(), String> {
    let CppType::LvalueReference { pointee } = reference_type else {
        return Err("C++ reference load requires a returned reference".into());
    };
    if Scalar::pointer_element(pointee, true).is_some()
        && same_scalar_type(&super::scalar::scalar_value_type(pointee), value_type)
    {
        Ok(())
    } else {
        Err("C++ reference load must read the referent's native type".into())
    }
}

impl CppScalarConversion {
    fn validate(&self, source: &CppType, logical_source: &str) -> Result<(), String> {
        self.span.validate(logical_source)?;
        if !same_scalar_type(source, &self.source_type) {
            return Err("C++ call conversion chain has a mismatched source type".into());
        }
        if self.cast_kind == CppScalarCastKind::ReferenceLoad {
            if self.explicit {
                return Err("C++ reference load must read the referent's native type".into());
            }
            return validate_reference_load(&self.source_type, &self.value_type);
        }
        if matches!(source, CppType::LvalueReference { .. }) {
            return Err("C++ call conversion of a reference must first load it".into());
        }
        if self.cast_kind == CppScalarCastKind::PointerQualification {
            return if super::scalar::pointer_qualification(&self.source_type, &self.value_type) {
                Ok(())
            } else {
                Err("C++ pointer qualification must only add pointee const".into())
            };
        }
        if self.cast_kind == CppScalarCastKind::BytePointerCast {
            return if self.explicit
                && super::scalar::byte_pointer_cast(&self.source_type, &self.value_type)
            {
                Ok(())
            } else {
                Err("C++ byte pointer conversion requires an explicit supported object-to-byte reinterpretation".into())
            };
        }
        if matches!(self.source_type, CppType::Pointer { .. })
            && self.cast_kind == CppScalarCastKind::NoOp
        {
            return if same_scalar_type(&self.source_type, &self.value_type) {
                Ok(())
            } else {
                Err("C++ pointer no-op conversion changed pointee identity".into())
            };
        }
        let from = Scalar::mutable_kind(&self.source_type)
            .ok_or("unsupported C++ call conversion operand")?;
        let to = Scalar::mutable_kind(&self.value_type)
            .ok_or("unsupported C++ call conversion result")?;
        let valid = match self.cast_kind {
            CppScalarCastKind::PointerQualification
            | CppScalarCastKind::BytePointerCast
            | CppScalarCastKind::ReferenceLoad => {
                unreachable!("checked before scalar conversions")
            }
            CppScalarCastKind::NoOp => same_scalar_type(&self.source_type, &self.value_type),
            CppScalarCastKind::IntegralCast => {
                to.is_integer()
                    && (!matches!(self.source_type, CppType::Enumeration { .. }) || self.explicit)
                    && !matches!(self.value_type, CppType::Enumeration { .. })
            }
            CppScalarCastKind::IntegralToEnumeration => {
                self.explicit && matches!(self.value_type, CppType::Enumeration { .. })
            }
            CppScalarCastKind::IntegralToBoolean => {
                from.is_integer()
                    && to == ScalarKind::Bool
                    && (!matches!(self.source_type, CppType::Enumeration { .. }) || self.explicit)
            }
            CppScalarCastKind::BooleanToSignedIntegral => {
                from == ScalarKind::Bool
                    && matches!(
                        to,
                        ScalarKind::Int32 | ScalarKind::Int64 | ScalarKind::Int128
                    )
            }
        };
        if !valid {
            return Err("C++ call conversion kind disagrees with its scalar types".into());
        }
        Ok(())
    }
}

fn validate_scalar_conversions(
    conversions: &[CppScalarConversion],
    result_type: &CppType,
    logical_source: &str,
) -> Result<(), String> {
    super::budget::limit(
        "scalar call-result conversions",
        conversions.len(),
        super::budget::MAX_SCALAR_CONVERSIONS,
    )?;
    let mut source = conversions
        .first()
        .map_or(result_type, |cast| &cast.source_type);
    for cast in conversions {
        crate::instrumentation::record_deterministic_work(1);
        cast.validate(source, logical_source)?;
        source = &cast.value_type;
    }
    if !same_scalar_type(source, result_type) {
        return Err("C++ converted call result disagrees with its destination type".into());
    }
    Ok(())
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppInitializer {
    /// Default-initialize an automatic scalar without inventing a value.
    Uninitialized,
    /// Initialize a new object from an admitted construction-return call.
    ConstructionCall {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        span: CppSpan,
    },
    Value {
        value: CppExpression,
    },
    Call {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        conversions: Vec<CppScalarConversion>,
        span: CppSpan,
    },
    Aggregate {
        fields: Vec<CppFieldInitializer>,
        span: CppSpan,
    },
    Constructor {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        span: CppSpan,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CppStatement {
    /// A Clang-resolved trivial copy assignment; no user-defined body is erased.
    /// Materialize a call result, trivially copy it into a live object, then end
    /// the RHS temporary's lifetime at this full-expression boundary.
    AssignConstructionCall {
        target: CppPlaceReference,
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        span: CppSpan,
    },
    TrivialCopy {
        target: CppPlaceReference,
        source: CppPlaceReference,
        span: CppSpan,
    },
    Declare {
        local: CppPlace,
        initializer: CppInitializer,
        span: CppSpan,
    },
    Assign {
        target: CppPlaceReference,
        value: CppExpression,
        span: CppSpan,
    },
    Store {
        pointer: CppExpression,
        value: CppExpression,
        span: CppSpan,
    },
    /// `target = new R{v...}`: allocate one simple record, initialize each
    /// field in declaration order, and assign its address to `target`. The
    /// allocation's failure ends the program (a `noexcept` function's
    /// `std::bad_alloc`), so the address is never null.
    NewObject {
        target: CppPlaceReference,
        record: CppType,
        fields: Vec<CppFieldInitializer>,
        span: CppSpan,
    },
    /// `delete p`: end the simple record `p` points to, which `new`
    /// allocated; its destruction does nothing, and deleting null does
    /// nothing.
    DeleteObject {
        pointer: CppExpression,
        span: CppSpan,
    },
    /// An assignment through a returned reference or one of its fields.
    /// C++17 sequences the right operand before evaluating the call.
    CallStore {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        field: Option<Box<CppFieldReference>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        compound_operator: Option<CppCompoundAssignment>,
        value: CppExpression,
        span: CppSpan,
    },
    MemberStore {
        object: CppPlaceReference,
        field: CppFieldReference,
        value: CppExpression,
        span: CppSpan,
    },
    /// A resolved constructor call for one embedded field in a constructor's
    /// declaration-ordered member-initializer prefix.
    MemberConstruct {
        object: CppPlaceReference,
        field: CppFieldReference,
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        span: CppSpan,
    },
    /// A polymorphic class's constructor's first statement: the resolved
    /// constructor call of its polymorphic base on the base subobject, run
    /// before the class's own members are initialized.
    BaseConstruct {
        object: CppPlaceReference,
        base: CppBaseReference,
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        span: CppSpan,
    },
    /// A polymorphic class's destructor's last statement: its base's
    /// written destructor on the base subobject, run after its own body.
    BaseDestruct {
        object: CppPlaceReference,
        base: CppBaseReference,
        callee: CppFunctionReference,
        span: CppSpan,
    },
    /// A resolved prvalue constructor whose body satisfies copy equivalence.
    ReturnConstruct {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    /// Forward the selected result destination through a resolved aggregate call.
    ReturnAggregateCall {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    /// A Clang-resolved trivial copy construction from a live record lvalue.
    ReturnRecord {
        source: CppPlaceReference,
        value_type: CppType,
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    Return {
        value: CppExpression,
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    ReturnVoid {
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    ReturnCall {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        value_type: CppType,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        conversions: Vec<CppScalarConversion>,
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    Throw {
        value: CppExpression,
        span: CppSpan,
    },
    /// A checked aggregate prvalue, erased to an opaque nominal payload only
    /// after every initializer has been evaluated. Runtime storage is private.
    ThrowAggregate {
        value_type: CppType,
        fields: Vec<CppFieldInitializer>,
        span: CppSpan,
    },
    /// The exact pinned standard constructor with its default error code.
    /// The runtime owns the opaque exception object and its destruction.
    ThrowIosFailure {
        constructor: CppLibraryAssertion,
        declaration_file: String,
        message: String,
        span: CppSpan,
    },
    Unreachable {
        span: CppSpan,
    },
    Assume {
        condition: CppExpression,
        span: CppSpan,
    },
    LibraryAssert {
        condition: CppExpression,
        contract: CppLibraryAssertion,
        #[serde(default)]
        metadata: Vec<CppLibraryMetadata>,
        specialization: Option<String>,
        span: CppSpan,
    },
    TryCatchInt32 {
        try_body: Vec<CppStatement>,
        binding: CppPlace,
        handler: Vec<CppStatement>,
        span: CppSpan,
    },
    Scope {
        body: Vec<CppStatement>,
        cleanups: Vec<CppCleanup>,
        span: CppSpan,
    },
    If {
        condition: CppCondition,
        then_branch: Vec<CppStatement>,
        else_branch: Vec<CppStatement>,
        span: CppSpan,
    },
    /// `while (condition) { body }`: the condition is an expression,
    /// evaluated before each iteration; the body's locals live for one
    /// iteration and need no destruction.
    While {
        condition: CppExpression,
        body: Vec<CppStatement>,
        span: CppSpan,
    },
    Call {
        callee: CppFunctionReference,
        arguments: Vec<CppCallArgument>,
        span: CppSpan,
    },
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CppSpan {
    pub file: String,
    pub start_line: u32,
    pub start_column: u32,
    pub end_line: u32,
    pub end_column: u32,
}

impl CppExport {
    pub(crate) fn validate(
        &self,
        logical_source: &str,
        selected: &[String],
        expected_exceptions: bool,
        expected_exception_behavior: CppExceptionBehavior,
        expected_rtti: bool,
        expected_dependencies: &[String],
    ) -> Result<(), String> {
        super::budget::check_inventories(self)?;
        let expected_schema = frontend_profile().artifact_schema;
        if self.schema != expected_schema {
            return Err(format!(
                "unsupported C++ exporter schema {}; expected {expected_schema}",
                self.schema
            ));
        }
        if self.language != LANGUAGE
            || self.profile.frontend != "clang"
            || self.profile.standard != STANDARD
            || self.profile.target != TARGET
            || self.profile.exceptions != expected_exceptions
            || self.profile.rtti != expected_rtti
        {
            return Err(format!(
                "C++ export profile must match the configured Clang {STANDARD} profile for {TARGET}"
            ));
        }
        if self.exception_behavior != expected_exception_behavior
            || (!matches!(self.exception_behavior, CppExceptionBehavior::NormalOnly)
                && !self.profile.exceptions)
        {
            return Err(
                "C++ exception behavior differs from the configured compiler profile".into(),
            );
        }
        let clang_version = &frontend_profile().clang_version;
        if !self
            .profile
            .frontend_version
            .contains(clang_version.as_str())
        {
            return Err(format!(
                "C++ export used `{}`; expected Clang {clang_version}",
                self.profile.frontend_version
            ));
        }
        if self.profile.compilation_directory.is_empty()
            || self.profile.compilation_directory.as_bytes().contains(&0)
            || self.profile.compilation_file.is_empty()
            || self.profile.compilation_file.as_bytes().contains(&0)
            || self.profile.compilation_command.is_empty()
            || self
                .profile
                .compilation_command
                .iter()
                .any(|argument| argument.is_empty() || argument.as_bytes().contains(&0))
        {
            return Err("C++ export is missing its selected compilation command identity".into());
        }
        let driver = Path::new(&self.profile.compilation_command[0])
            .file_name()
            .and_then(|name| name.to_str());
        if !matches!(driver, Some("clang++" | "clang++-19")) {
            return Err("C++ export compilation command does not use pinned Clang".into());
        }
        if self.logical_source != logical_source {
            return Err(format!(
                "C++ export names logical source `{}` instead of `{logical_source}`",
                self.logical_source
            ));
        }
        if self.dependencies != expected_dependencies {
            return Err(format!(
                "C++ export dependencies {:?} differ from configured dependencies {:?}",
                self.dependencies, expected_dependencies
            ));
        }
        super::budget::limit(
            "preprocessor files",
            self.preprocessor_files.len(),
            MAX_PREPROCESSOR_FILES,
        )?;
        if self.preprocessor_files.is_empty() {
            return Err("C++ export has an invalid preprocessor file inventory size".into());
        }
        let mut previous_file: Option<&str> = None;
        for file in &self.preprocessor_files {
            if !Path::new(&file.accessed_path).is_absolute()
                || !Path::new(&file.canonical_path).is_absolute()
                || file.accessed_path.as_bytes().contains(&0)
                || file.canonical_path.as_bytes().contains(&0)
                || previous_file.is_some_and(|previous| previous >= file.accessed_path.as_str())
            {
                return Err(
                    "C++ export preprocessor files must be sorted unique absolute paths".into(),
                );
            }
            previous_file = Some(&file.accessed_path);
        }
        let mut declaration_sources = BTreeSet::from([logical_source.to_string()]);
        let mut previous_dependency: Option<&str> = None;
        for dependency in &self.dependencies {
            if !valid_relative_source_path(dependency)
                || previous_dependency.is_some_and(|previous| previous >= dependency.as_str())
            {
                return Err("C++ export dependencies must be unique sorted relative paths".into());
            }
            previous_dependency = Some(dependency);
            declaration_sources.insert(dependency.clone());
        }
        if self.functions.len() != selected.len() {
            return Err(format!(
                "C++ export has {} selected functions for {} selected names",
                self.functions.len(),
                selected.len()
            ));
        }
        for (exported, function) in self.functions.iter().zip(selected) {
            let expected_name = match &exported.function_kind {
                CppFunctionKind::Method { record_name, .. }
                | CppFunctionKind::StaticMethod { record_name, .. } => {
                    let prefix = format!("{record_name}::");
                    let member = function.strip_prefix(&prefix).ok_or_else(|| {
                        "selected C++ method requires a qualified Class::method selector"
                            .to_string()
                    })?;
                    format!(
                        "{record_name}_{}",
                        if member == "operator=" {
                            "operator_assign"
                        } else if member == "operator+=" {
                            "operator_add_assign"
                        } else if member == "operator-=" {
                            "operator_subtract_assign"
                        } else if member == "operator[]" {
                            "operator_index"
                        } else {
                            member
                        }
                    )
                }
                _ => function.replace("::", "_"),
            };
            if exported.name != expected_name {
                return Err(format!(
                    "C++ export resolved `{}` instead of selected function `{function}`",
                    exported.name
                ));
            }
            if !matches!(
                exported.function_kind,
                CppFunctionKind::Free
                    | CppFunctionKind::StaticMethod { .. }
                    | CppFunctionKind::Method { .. }
            ) {
                return Err("the selected C++ declaration must be a free function".into());
            }
        }

        if (self.profile.rtti
            || (self.profile.exceptions
                && matches!(self.exception_behavior, CppExceptionBehavior::NormalOnly)))
            && self
                .records
                .iter()
                .any(|record| record.destructor.is_some())
        {
            return Err(
                "exception- or RTTI-enabled normal-only C++ records require trivial destruction"
                    .into(),
            );
        }
        if self.exception_behavior != CppExceptionBehavior::Typed
            && self.records.iter().any(|record| {
                crate::instrumentation::record_deterministic_work(1);
                !record.is_layout_free()
                    && record.fields.is_empty()
                    && record.base.is_none()
                    && !record.polymorphic
            })
        {
            return Err("empty C++ record tags require the typed exception profile".into());
        }
        let records =
            validate_record_inventory(&self.records, logical_source, &declaration_sources)?;

        let CheckedConstants {
            declarations: constants,
            dependencies: constant_dependencies,
        } = validate_constant_inventory(&self.constants, logical_source, &declaration_sources)?;

        for function in &self.functions {
            if function.axiom.is_some() {
                return Err("the selected C++ function cannot be a standard-library axiom".into());
            }
            if function.external {
                return Err("the selected C++ function must be defined in its source".into());
            }
            function.span.validate(logical_source)?;
        }
        let mut functions = BTreeMap::new();
        let mut referenced_constants = BTreeSet::new();
        for source in self.functions.iter().chain(&self.reachable_functions) {
            if source.is_pure_virtual() {
                source.span.validate(logical_source)?;
                source.validate_pure_virtual(&records)?;
                if functions
                    .insert(source.declaration_id.clone(), source)
                    .is_some()
                {
                    return Err(format!(
                        "duplicate C++ function declaration identity `{}`",
                        source.declaration_id
                    ));
                }
                continue;
            }
            if let Some(generic) = &source.generic_instance {
                source.span.validate_in(&declaration_sources)?;
                source.validate_generic_instance(&records)?;
                let found = self
                    .functions
                    .iter()
                    .chain(&self.reachable_functions)
                    .find(|candidate| candidate.declaration_id == generic.declaration_id);
                if !found.is_some_and(|method| {
                    method.generic_instance.is_none()
                        && method.parameters.len() == source.parameters.len()
                        && method.virtual_method.is_some() == source.virtual_method.is_some()
                        && std::mem::discriminant(&method.function_kind)
                            == std::mem::discriminant(&source.function_kind)
                }) {
                    return Err(format!(
                        "C++ generic instance `{}` names no exported method of its signature",
                        source.name
                    ));
                }
                if functions
                    .insert(source.declaration_id.clone(), source)
                    .is_some()
                {
                    return Err(format!(
                        "duplicate C++ function declaration identity `{}`",
                        source.declaration_id
                    ));
                }
                continue;
            }
            if source.external {
                if source.axiom.is_some() {
                    return Err(format!(
                        "C++ function `{}` cannot be both external and a standard-library axiom",
                        source.name
                    ));
                }
                source.span.validate_in(&declaration_sources)?;
                source.validate_external(&records)?;
                if functions
                    .insert(source.declaration_id.clone(), source)
                    .is_some()
                {
                    return Err(format!(
                        "duplicate C++ function declaration identity `{}`",
                        source.declaration_id
                    ));
                }
                continue;
            }
            if source.axiom.is_some() {
                source.validate_axiom(&records)?;
                if functions
                    .insert(source.declaration_id.clone(), source)
                    .is_some()
                {
                    return Err(format!(
                        "duplicate C++ function declaration identity `{}`",
                        source.declaration_id
                    ));
                }
                continue;
            }
            source.span.validate_in(&declaration_sources)?;
            if source.span.file != logical_source
                && matches!(source.function_kind, CppFunctionKind::Destructor { .. })
            {
                return Err(
                    "C++ header destructors remain outside the executable graph profile".into(),
                );
            }
            source.validate(
                &source.span.file,
                &declaration_sources,
                &records,
                self.profile.exceptions,
                self.exception_behavior,
            )?;
            source.validate_constant_references(
                &source.span.file,
                &constants,
                &mut referenced_constants,
            )?;
            if functions
                .insert(source.declaration_id.clone(), source)
                .is_some()
            {
                return Err(format!(
                    "duplicate C++ function declaration identity `{}`",
                    source.declaration_id
                ));
            }
        }
        let mut reachable_constants = referenced_constants.clone();
        let mut pending = referenced_constants.into_iter().collect::<Vec<_>>();
        while let Some(declaration_id) = pending.pop() {
            if let Some(Some(dependency)) = constant_dependencies.get(&declaration_id)
                && reachable_constants.insert(dependency.clone())
            {
                pending.push(dependency.clone());
            }
        }
        if reachable_constants != constants.keys().cloned().collect() {
            return Err(
                "C++ export contains a constant outside the selected function graph".into(),
            );
        }

        for record in &self.records {
            let Some(destructor) = &record.destructor else {
                continue;
            };
            let target = functions.get(&destructor.declaration_id).ok_or_else(|| {
                format!(
                    "C++ record `{}` refers to missing destructor definition `{}`",
                    record.name, destructor.declaration_id
                )
            })?;
            if target.name != destructor.name {
                return Err(format!(
                    "C++ destructor declaration `{}` is named `{}`, not `{}`",
                    destructor.declaration_id, target.name, destructor.name
                ));
            }
            if !matches!(
                &target.function_kind,
                CppFunctionKind::Destructor {
                    record_declaration_id,
                    record_name,
                } if record_declaration_id == &record.declaration_id
                    && record_name == &record.name
            ) {
                return Err(format!(
                    "C++ record `{}` has a mismatched destructor declaration",
                    record.name
                ));
            }
        }

        validate_virtual_methods(&functions)?;
        let mut visiting = Vec::new();
        let mut visited = BTreeMap::new();
        for function in &self.functions {
            validate_reachable_calls(
                &function.declaration_id,
                &functions,
                &records,
                self.exception_behavior,
                &mut visiting,
                &mut visited,
            )?;
        }
        // A record's written destructor is its own, though no local of the
        // record may run it.
        for destructor in self
            .records
            .iter()
            .filter_map(|record| record.destructor.as_ref())
        {
            validate_reachable_calls(
                &destructor.declaration_id,
                &functions,
                &records,
                self.exception_behavior,
                &mut visiting,
                &mut visited,
            )?;
        }
        // A reachable override brings the methods it overrides, whose
        // contracts it refines, though no call may reach them; a generic
        // method's reachable instance brings the method it is an instance of.
        let mut pending = visited.keys().cloned().collect::<Vec<_>>();
        while let Some(declaration_id) = pending.pop() {
            let function = functions[declaration_id.as_str()];
            let overrides = function
                .virtual_method
                .iter()
                .flat_map(|method| &method.overrides)
                .chain(&function.generic_instance);
            for overridden in overrides {
                crate::instrumentation::record_deterministic_work(1);
                if !visited.contains_key(&overridden.declaration_id) {
                    validate_reachable_calls(
                        &overridden.declaration_id,
                        &functions,
                        &records,
                        self.exception_behavior,
                        &mut visiting,
                        &mut visited,
                    )?;
                    pending.push(overridden.declaration_id.clone());
                }
            }
        }
        validate_reachable_records(&functions, &records)?;
        super::construction::validate_returns(&functions, &records)?;
        if visited.len() != functions.len() {
            return Err(
                "C++ export contains a function outside the selected function's reachable graph"
                    .into(),
            );
        }
        Ok(())
    }
}

#[derive(Debug, Default)]
pub(super) struct RecordIndex<'a> {
    declarations: BTreeMap<String, &'a CppRecord>,
    fields: BTreeMap<(&'a str, &'a str), &'a CppField>,
    has_destructors: bool,
    /// The class template instances that hold a value of an abstract type
    /// argument, whose fields are at their `offsetof` terms.
    symbolic: BTreeMap<String, crate::kernel::SymbolicLayoutName>,
}

impl<'a> RecordIndex<'a> {
    pub(super) fn new(declarations: BTreeMap<String, &'a CppRecord>) -> Self {
        let mut fields = BTreeMap::new();
        let mut has_destructors = false;
        for record in declarations.values() {
            has_destructors |= record.destructor.is_some();
            for field in &record.fields {
                crate::instrumentation::record_deterministic_work(1);
                fields.insert(
                    (
                        record.declaration_id.as_str(),
                        field.declaration_id.as_str(),
                    ),
                    field,
                );
            }
        }
        Self {
            declarations,
            fields,
            has_destructors,
            symbolic: BTreeMap::new(),
        }
    }

    /// Where `field` of `record` starts: its `offsetof` term in a symbolic
    /// record, else its byte offset.
    pub(super) fn field_offset(
        &self,
        record: &CppRecord,
        field: &CppField,
    ) -> Result<crate::kernel::LayoutOffset, String> {
        match self.symbolic.get(&record.name) {
            Some(layout) => layout
                .field_index(&field.name)
                .map(|index| layout.field_offset(index))
                .ok_or_else(|| {
                    format!(
                        "C++ symbolic record `{}` has no field `{}`",
                        record.name, field.name
                    )
                }),
            None => Ok(crate::kernel::LayoutOffset::Bytes(field.offset_bytes)),
        }
    }

    /// This index with the symbolic layouts of `layouts`, so a projection
    /// through a field of such a record is that field's `offsetof` term.
    pub(super) fn with_symbolic_layouts(
        mut self,
        layouts: &BTreeMap<String, crate::languages::interface::RecordLayout>,
    ) -> Self {
        self.symbolic = layouts
            .iter()
            .filter_map(|(name, layout)| {
                crate::instrumentation::record_deterministic_work(1);
                Some((name.clone(), layout.symbolic_layout()?))
            })
            .collect();
        self
    }

    pub(super) fn has_destructors(&self) -> bool {
        self.has_destructors
    }

    pub(super) fn resolve_returned_field<'s>(
        &'s self,
        reference_type: &'s CppType,
        field: &CppFieldReference,
    ) -> Result<(&'s CppType, crate::kernel::LayoutOffset), String> {
        if !matches!(reference_type, CppType::LvalueReference { pointee }
            if matches!(pointee.as_ref(), CppType::Record { .. }))
        {
            return Err("C++ returned field requires a record lvalue reference".into());
        }
        let (field_type, offset) =
            self.resolve_path(reference_type, [ProjectionRef::Field(field)])?;
        if Scalar::of(field_type).is_none() {
            return Err("C++ returned field requires a supported scalar type".into());
        }
        Ok((field_type, offset))
    }

    pub(super) fn resolve_path<'b, 's, P: Into<ProjectionRef<'b>>>(
        &'s self,
        root_type: &'s CppType,
        path: impl IntoIterator<Item = P>,
    ) -> Result<(&'s CppType, crate::kernel::LayoutOffset), String> {
        let mut value_type = match root_type {
            CppType::LvalueReference { pointee } => pointee.as_ref(),
            value => value,
        };
        let mut offset = 0u32;
        // A field of a symbolic record is at its `offsetof` term, which ends
        // the path: its fields are scalars, pointers and abstract values.
        let mut symbolic_field = None;
        let mut root = true;
        for reference in path {
            crate::instrumentation::record_deterministic_work(1);
            // A record pointer parameter or local roots `p->field`: the
            // first projection reads the record it points to.
            if std::mem::take(&mut root)
                && let CppType::Pointer { pointee } = value_type
                && super::scalar::record_pointee(value_type).is_some()
            {
                value_type = pointee.as_ref();
            }
            let CppType::Record {
                declaration_id,
                name,
                ..
            } = value_type
            else {
                return Err("C++ field projection requires a record object".into());
            };
            if validate_record_reference(self, declaration_id, name)?.is_layout_free() {
                return Err(format!(
                    "C++ record `{name}` has no layout for a field or base projection"
                ));
            }
            let reference = match reference.into() {
                ProjectionRef::Field(field) => field,
                ProjectionRef::Base(base) => {
                    if base.record_declaration_id != *declaration_id {
                        return Err(
                            "C++ base projection belongs to the wrong derived record".into()
                        );
                    }
                    let owner = self[declaration_id]
                        .base
                        .as_ref()
                        .ok_or("C++ base projection requires a declared base subobject")?;
                    let CppType::Record {
                        declaration_id: target_id,
                        name: target_name,
                        ..
                    } = &owner.value_type
                    else {
                        return Err("C++ base projection requires a nominal record base".into());
                    };
                    if &base.base_declaration_id != target_id || &base.base_name != target_name {
                        return Err("C++ base projection has the wrong nominal base target".into());
                    }
                    if symbolic_field.is_some() {
                        return Err("C++ projection continues past a symbolic field".into());
                    }
                    offset = offset
                        .checked_add(owner.offset_bytes)
                        .ok_or("C++ base projection offset overflows")?;
                    value_type = &owner.value_type;
                    continue;
                }
            };
            if reference.record_declaration_id != *declaration_id {
                return Err(format!(
                    "C++ field `{}` belongs to the wrong record declaration",
                    reference.name
                ));
            }
            let field = self
                .fields
                .get(&(declaration_id.as_str(), reference.declaration_id.as_str()))
                .ok_or_else(|| {
                    format!(
                        "C++ member access refers to unknown field declaration `{}`",
                        reference.declaration_id
                    )
                })?;
            if field.name != reference.name {
                return Err(format!(
                    "C++ field declaration `{}` is named `{}`, not `{}`",
                    reference.declaration_id, field.name, reference.name
                ));
            }
            if symbolic_field.is_some() {
                return Err("C++ projection continues past a symbolic field".into());
            }
            if let Some(layout) = self.symbolic.get(name)
                && let Some(index) = layout.field_index(&field.name)
                && layout.field_offset(index).bytes().is_none()
            {
                if offset != 0 {
                    return Err(format!(
                        "C++ field `{}` of a symbolic record is reached at a byte offset",
                        field.name
                    ));
                }
                symbolic_field = Some(layout.field_offset(index));
            } else {
                offset = offset
                    .checked_add(field.offset_bytes)
                    .ok_or("C++ field projection offset overflows")?;
            }
            value_type = &field.value_type;
        }
        Ok((
            value_type,
            symbolic_field.unwrap_or(crate::kernel::LayoutOffset::Bytes(offset)),
        ))
    }
}

impl<'a> std::ops::Deref for RecordIndex<'a> {
    type Target = BTreeMap<String, &'a CppRecord>;
    fn deref(&self) -> &Self::Target {
        &self.declarations
    }
}

fn validate_record_inventory<'a>(
    inventory: &'a [CppRecord],
    logical_source: &str,
    declaration_sources: &BTreeSet<String>,
) -> Result<RecordIndex<'a>, String> {
    let mut records = BTreeMap::new();
    let mut record_names = BTreeSet::new();
    let mut field_identities = BTreeSet::new();
    for record in inventory {
        crate::instrumentation::record_deterministic_work(1);
        if !record_names.insert(record.name.as_str()) {
            return Err("C++ record profile does not support same-named record layouts".into());
        }
        for field in &record.fields {
            crate::instrumentation::record_deterministic_work(1);
            if !field_identities.insert(field.declaration_id.as_str()) {
                return Err(format!(
                    "duplicate C++ field declaration identity `{}`",
                    field.declaration_id
                ));
            }
            field.value_type.validate_aliases_in(declaration_sources)?;
        }
        if records
            .insert(record.declaration_id.clone(), record)
            .is_some()
        {
            return Err(format!(
                "duplicate C++ record declaration identity `{}`",
                record.declaration_id
            ));
        }
    }
    let records = RecordIndex::new(records);
    for record in inventory {
        record.validate(logical_source, declaration_sources, &records)?;
    }
    record_layout_order(&records)?;
    Ok(records)
}

// Resolve embedded declarations once, without recursively expanding shared layouts.
// The returned order places every child before its owners.
pub(super) fn record_layout_order<'a>(
    records: &BTreeMap<String, &'a CppRecord>,
) -> Result<Vec<&'a CppRecord>, String> {
    let mut remaining = BTreeMap::new();
    let mut owners: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut ready = Vec::new();
    for (id, record) in records {
        crate::instrumentation::record_deterministic_work(1);
        let mut count = 0;
        for (value_type, is_base) in record
            .fields
            .iter()
            .map(|field| (&field.value_type, false))
            .chain(record.base.iter().map(|base| (&base.value_type, true)))
        {
            crate::instrumentation::record_deterministic_work(1);
            if let CppType::Record {
                declaration_id,
                name,
                is_const,
            } = value_type
            {
                let child = validate_record_reference(records, declaration_id, name)?;
                // A polymorphic base's destructor runs from the class's own.
                let destroyed_by_owner =
                    is_base && record.polymorphic && record.destructor.is_some();
                if child.is_layout_free()
                    || *is_const
                    || (child.destructor.is_some() && !destroyed_by_owner)
                {
                    return Err("embedded C++ record fields require mutable, trivially destructible records".into());
                }
                count += 1;
                owners.entry(declaration_id).or_default().push(id);
            }
        }
        remaining.insert(id.as_str(), count);
        if count == 0 {
            ready.push(id.as_str());
        }
    }
    let mut ordered = Vec::with_capacity(records.len());
    while let Some(id) = ready.pop() {
        ordered.push(records[id]);
        if let Some(parents) = owners.get(id) {
            for parent in parents {
                crate::instrumentation::record_deterministic_work(1);
                let count = remaining.get_mut(parent).expect("indexed record owner");
                *count -= 1;
                if *count == 0 {
                    ready.push(parent);
                }
            }
        }
    }
    if ordered.len() != records.len() {
        return Err("C++ embedded record declarations contain a by-value cycle".into());
    }
    Ok(ordered)
}

// Every layout must belong to a typed declaration in the selected graph.
// This structural check is separate from the supported field-type policy.
fn validate_reachable_records(
    functions: &BTreeMap<String, &CppFunction>,
    records: &RecordIndex<'_>,
) -> Result<(), String> {
    let mut referenced = BTreeSet::new();
    fn reference<'a>(value_type: &'a CppType, referenced: &mut BTreeSet<&'a str>) {
        match value_type {
            CppType::Record { declaration_id, .. } => {
                referenced.insert(declaration_id);
            }
            CppType::LvalueReference { pointee } | CppType::Pointer { pointee } => {
                reference(pointee, referenced)
            }
            _ => {}
        }
    }
    for function in functions.values() {
        // Record-valued forwarding may have no declaration or receiver in
        // the body. Its result layout is still part of the reachable interface.
        crate::instrumentation::record_deterministic_work(1);
        reference(&function.return_type, &mut referenced);
        for parameter in &function.parameters {
            crate::instrumentation::record_deterministic_work(1);
            reference(&parameter.value_type, &mut referenced);
        }
        match &function.function_kind {
            CppFunctionKind::Method {
                record_declaration_id,
                ..
            }
            | CppFunctionKind::Constructor {
                record_declaration_id,
                ..
            }
            | CppFunctionKind::Destructor {
                record_declaration_id,
                ..
            } => {
                referenced.insert(record_declaration_id.as_str());
            }
            _ => {}
        }
        let mut pending = vec![function.body.as_slice()];
        while let Some(body) = pending.pop() {
            for statement in body {
                crate::instrumentation::record_deterministic_work(1);
                match statement {
                    CppStatement::ThrowAggregate { value_type, .. } => {
                        reference(value_type, &mut referenced)
                    }
                    CppStatement::Declare { local, .. } => {
                        reference(&local.value_type, &mut referenced)
                    }
                    CppStatement::Scope { body, .. } | CppStatement::While { body, .. } => {
                        pending.push(body)
                    }
                    CppStatement::If {
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        pending.push(then_branch);
                        pending.push(else_branch);
                    }
                    CppStatement::TryCatchInt32 {
                        try_body, handler, ..
                    } => {
                        pending.push(try_body);
                        pending.push(handler);
                    }
                    _ => {}
                }
            }
        }
    }
    let mut pending: Vec<_> = referenced.iter().copied().collect();
    while let Some(id) = pending.pop() {
        let record = records
            .get(id)
            .ok_or_else(|| format!("unknown C++ record declaration `{id}`"))?;
        for value_type in record
            .fields
            .iter()
            .map(|field| &field.value_type)
            .chain(record.base.iter().map(|base| &base.value_type))
        {
            crate::instrumentation::record_deterministic_work(1);
            // An embedded record, or the one a pointer field points to.
            let target = match value_type {
                CppType::Record { declaration_id, .. } => Some(declaration_id.as_str()),
                pointer => super::scalar::record_pointee(pointer).map(|(id, _)| id),
            };
            if let Some(declaration_id) = target
                && referenced.insert(declaration_id)
            {
                pending.push(declaration_id);
            }
        }
    }
    if referenced != records.keys().map(String::as_str).collect() {
        return Err("C++ export contains a record outside the selected function graph".into());
    }
    Ok(())
}

impl CppRecord {
    fn require_constructor_local_layout(&self) -> Result<(), String> {
        if self.is_layout_free() {
            return Err(format!(
                "C++ record `{}` has no layout for automatic storage",
                self.name
            ));
        }
        if self.polymorphic {
            return Err("automatic polymorphic C++ objects remain unsupported".into());
        }
        if self.base.is_some() {
            return Err("automatic C++ objects with base subobjects remain unsupported".into());
        }
        Ok(())
    }

    /// A polymorphic class constructed in place: its own fields after the
    /// vtable pointer, and at most one polymorphic base with no base of its
    /// own, built first by its constructor and destroyed last by its
    /// destructor, each run from the class's own.
    fn require_polymorphic_construction_layout(
        &self,
        records: &BTreeMap<String, &CppRecord>,
    ) -> Result<(), String> {
        if !self.polymorphic {
            return self.require_constructor_local_layout();
        }
        // Its constructor's validation decides how the base is built: by
        // the base's own constructor, or implicitly when it has no fields.
        if let Some(base) = &self.base {
            self.require_constructed_polymorphic_base(base, records)?;
        }
        Ok(())
    }

    /// A polymorphic base its derived class's constructor builds by calling
    /// the base's own constructor: polymorphic, with no base or destructor of
    /// its own; its fields are the base constructor's to initialize.
    fn require_constructed_polymorphic_base(
        &self,
        base: &CppBase,
        records: &BTreeMap<String, &CppRecord>,
    ) -> Result<(), String> {
        let CppType::Record {
            declaration_id,
            name,
            ..
        } = &base.value_type
        else {
            return Err("C++ base subobject is not a record".into());
        };
        let base_record = validate_record_reference(records, declaration_id, name)?;
        if !base_record.polymorphic
            || base_record.base.is_some()
            || (base_record.destructor.is_some() && self.destructor.is_none())
        {
            return Err("a C++ constructor builds only a polymorphic base with no base of its own, whose destructor, if any, the class's own destructor runs".into());
        }
        Ok(())
    }

    fn require_empty_polymorphic_base(
        &self,
        base: &CppBase,
        records: &BTreeMap<String, &CppRecord>,
    ) -> Result<(), String> {
        let CppType::Record {
            declaration_id,
            name,
            ..
        } = &base.value_type
        else {
            return Err("C++ base subobject is not a record".into());
        };
        let base_record = validate_record_reference(records, declaration_id, name)?;
        if !base_record.polymorphic
            || !base_record.fields.is_empty()
            || base_record.base.is_some()
            || base_record.destructor.is_some()
        {
            return Err("C++ objects with base subobjects remain unsupported, except a polymorphic class's polymorphic base with no fields, bases, or destructor".into());
        }
        Ok(())
    }

    /// A polymorphic class built by its implicit default constructor from
    /// its default member initializers: its own fields after the vtable
    /// pointer, none embedding a record, and at most a base that has no
    /// fields, whose construction only sets that pointer.
    fn require_member_initialized_polymorphic_layout(
        &self,
        records: &BTreeMap<String, &CppRecord>,
    ) -> Result<(), String> {
        if let Some(base) = &self.base {
            self.require_empty_polymorphic_base(base, records)?;
        }
        if self
            .fields
            .iter()
            .any(|field| matches!(field.value_type, CppType::Record { .. }))
        {
            return Err(
                "automatic C++ objects with embedded record fields remain unsupported".into(),
            );
        }
        Ok(())
    }

    fn require_flat_local_layout(&self) -> Result<(), String> {
        self.require_constructor_local_layout()?;
        if self
            .fields
            .iter()
            .any(|field| matches!(field.value_type, CppType::Record { .. }))
        {
            return Err(
                "automatic C++ objects with embedded record fields remain unsupported".into(),
            );
        }
        Ok(())
    }

    fn validate(
        &self,
        logical_source: &str,
        sources: &BTreeSet<String>,
        records: &RecordIndex<'_>,
    ) -> Result<(), String> {
        if self.declaration_id.is_empty() || self.name.is_empty() {
            return Err("C++ record is missing declaration identity".into());
        }
        if self.is_layout_free() && self.span.file == "<system>" {
            if !super::standard_library::LAYOUT_FREE_RECORDS
                .contains(&self.path.join("::").as_str())
                || self.span.start_line != 0
                || self.span.start_column != 0
                || self.span.end_line != 0
                || self.span.end_column != 0
            {
                return Err(format!(
                    "unrecognized layout-free C++ library record `{}`",
                    self.name
                ));
            }
        } else {
            self.span.validate_in(sources)?;
        }
        if self.is_layout_free() {
            if !self.fields.is_empty()
                || self.base.is_some()
                || self.polymorphic
                || self.destructor.is_some()
                || !self.byte_template_arguments.is_empty()
            {
                return Err(format!(
                    "layout-free C++ record `{}` supplies storage or lifetime metadata",
                    self.name
                ));
            }
            return Ok(());
        }
        if self.byte_template_arguments.len() > 32
            || !self
                .name
                .split("__")
                .skip(1)
                .enumerate()
                .filter_map(|(index, part)| match part {
                    "std_byte" => Some((index as u32, false)),
                    "const_std_byte" => Some((index as u32, true)),
                    _ => None,
                })
                .eq(self.byte_template_arguments.iter().map(|argument| {
                    (
                        argument.index,
                        matches!(
                            argument.value_type,
                            CppType::Enumeration { is_const: true, .. }
                        ),
                    )
                }))
        {
            return Err("C++ standard-byte template identity is incomplete".into());
        }
        let mut previous_index = None;
        for argument in &self.byte_template_arguments {
            crate::instrumentation::record_deterministic_work(1);
            if argument.index >= 32
                || previous_index.is_some_and(|previous| previous >= argument.index)
                || !super::scalar::is_standard_byte(&argument.value_type)
            {
                return Err("C++ standard-byte template argument is invalid".into());
            }
            argument.value_type.validate_aliases_in(sources)?;
            previous_index = Some(argument.index);
        }
        if let Some(destructor) = &self.destructor {
            if destructor.declaration_id.is_empty() || destructor.name.is_empty() {
                return Err(format!(
                    "C++ record `{}` has an unidentified destructor",
                    self.name
                ));
            }
            destructor.span.validate(logical_source)?;
        }
        if self.alignment_bytes == 0
            || !self.alignment_bytes.is_power_of_two()
            || self.size_bytes == 0
            || !self.size_bytes.is_multiple_of(self.alignment_bytes)
        {
            return Err(format!("C++ record `{}` has an invalid layout", self.name));
        }
        if let Some(base) = &self.base {
            base.span.validate_in(sources)?;
            let CppType::Record {
                declaration_id,
                name,
                is_const: false,
            } = &base.value_type
            else {
                return Err("C++ base subobject requires a mutable nominal record type".into());
            };
            let child = validate_record_reference(records, declaration_id, name)?;
            // A polymorphic class extends its polymorphic base: the whole base,
            // vtable pointer first, then its own fields. A base destructor
            // that runs code runs from the class's own destructor.
            if self.polymorphic || child.polymorphic {
                if !self.polymorphic
                    || !child.polymorphic
                    || base.span.file != self.span.file
                    || (child.destructor.is_some() && self.destructor.is_none())
                    || base.offset_bytes != 0
                    || base.size_bytes != child.size_bytes
                    || self.size_bytes < child.size_bytes
                    || self.alignment_bytes < child.alignment_bytes
                    || self
                        .fields
                        .iter()
                        .any(|field| field.offset_bytes < child.size_bytes)
                {
                    return Err(format!(
                        "C++ record `{}` has an invalid polymorphic base layout",
                        self.name
                    ));
                }
            } else if base.span.file != self.span.file
                || !self.fields.is_empty()
                || self.destructor.is_some()
                || child.destructor.is_some()
                || base.offset_bytes != 0
                || base.size_bytes != child.size_bytes
                || self.size_bytes != child.size_bytes
                || self.alignment_bytes != child.alignment_bytes
            {
                return Err(format!(
                    "C++ record `{}` has an invalid single-base layout",
                    self.name
                ));
            }
        }
        let vtable_pointer = 8u32;
        if self.polymorphic
            && self.base.is_none()
            && (self.size_bytes < vtable_pointer
                || self.alignment_bytes < vtable_pointer
                || self
                    .fields
                    .iter()
                    .any(|field| field.offset_bytes < vtable_pointer))
        {
            return Err(format!(
                "C++ record `{}` has no room for its vtable pointer",
                self.name
            ));
        }
        let mut identities = std::collections::BTreeSet::new();
        let mut names = std::collections::BTreeSet::new();
        let mut previous_end = 0u32;
        for field in &self.fields {
            field.span.validate_in(sources)?;
            if field.span.file != self.span.file {
                return Err(format!(
                    "C++ record `{}` field declaration has a different source",
                    self.name
                ));
            }
            if field.declaration_id.is_empty() || field.name.is_empty() {
                return Err(format!(
                    "C++ record `{}` has an unidentified field",
                    self.name
                ));
            }
            if !identities.insert(field.declaration_id.clone()) || !names.insert(field.name.clone())
            {
                return Err(format!("C++ record `{}` has a duplicate field", self.name));
            }
            let (size, alignment) = match &field.value_type {
                CppType::Integer { .. } | CppType::Enumeration { .. } => {
                    match Scalar::mutable_kind(&field.value_type) {
                        Some(ScalarKind::UInt8) => (1, 1),
                        Some(ScalarKind::Int32 | ScalarKind::UInt32) => (4, 4),
                        Some(ScalarKind::Int64 | ScalarKind::UInt64) => (8, 8),
                        _ => return Err(
                            "record field requires a mutable 32/64-bit integer or unsigned byte"
                                .into(),
                        ),
                    }
                }
                CppType::Pointer { .. }
                    if let Some((declaration_id, name)) =
                        super::scalar::record_pointee(&field.value_type) =>
                {
                    validate_record_reference(records, declaration_id, name)?;
                    (8, 8)
                }
                CppType::Pointer { pointee } => {
                    require_native_pointer_element(pointee, true, "record pointer field")?;
                    (8, 8)
                }
                CppType::Array { element, length } => {
                    require_native_pointer_element(element, false, "record array field element")?;
                    let width = match Scalar::of(element).map(|scalar| scalar.kind) {
                        Some(ScalarKind::UInt8) => 1u32,
                        _ => 4,
                    };
                    let size = length
                        .checked_mul(width)
                        .filter(|size| *length > 0 && *size <= i32::MAX as u32)
                        .ok_or("C++ record array field has an unsupported length")?;
                    (size, width)
                }
                CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                } => {
                    let child = validate_record_reference(records, declaration_id, name)?;
                    (child.size_bytes, child.alignment_bytes)
                }
                // A generic template's abstract type argument is a word.
                CppType::Parameter {
                    is_const: false, ..
                } => (
                    crate::kernel::ABSTRACT_VALUE_WIDTH,
                    crate::kernel::ABSTRACT_VALUE_WIDTH,
                ),
                _ => {
                    return Err(format!(
                        "C++ record field `{}.{}` is outside the scalar/pointer/embedded-record slice",
                        self.name, field.name
                    ));
                }
            };
            let end = field
                .offset_bytes
                .checked_add(field.size_bytes)
                .ok_or_else(|| format!("C++ record `{}` field layout overflows", self.name))?;
            if field.size_bytes != size
                || alignment == 0
                || self.alignment_bytes < alignment
                || field.offset_bytes % alignment != 0
                || field.offset_bytes < previous_end
                || end > self.size_bytes
            {
                return Err(format!(
                    "C++ record field `{}.{}` has an invalid layout",
                    self.name, field.name
                ));
            }
            previous_end = end;
        }
        Ok(())
    }
}

/// Checks each virtual method's overrides against the methods they name:
/// both are methods of polymorphic records with one signature, and each
/// edge is listed from both ends.
fn validate_virtual_methods(functions: &BTreeMap<String, &CppFunction>) -> Result<(), String> {
    let method = |declaration_id: &str, name: &str| -> Result<&CppFunction, String> {
        let target = functions.get(declaration_id).ok_or_else(|| {
            format!("C++ virtual method `{name}` refers to missing declaration `{declaration_id}`")
        })?;
        if target.name != name || target.virtual_method.is_none() {
            return Err(format!(
                "C++ declaration `{declaration_id}` is not the virtual method `{name}`"
            ));
        }
        Ok(target)
    };
    let lists = |listed: &[CppFunctionReference], declaration_id: &str| {
        listed
            .iter()
            .any(|reference| reference.declaration_id == declaration_id)
    };
    for function in functions.values() {
        let Some(virtual_method) = &function.virtual_method else {
            continue;
        };
        if !matches!(function.function_kind, CppFunctionKind::Method { .. })
            || !function.declared_noexcept
        {
            return Err(format!(
                "C++ virtual method `{}` must be a noexcept non-static method",
                function.name
            ));
        }
        for overridden in &virtual_method.overrides {
            crate::instrumentation::record_deterministic_work(1);
            let target = method(&overridden.declaration_id, &overridden.name)?;
            let CppFunctionKind::Method { is_const, .. } = &function.function_kind else {
                unreachable!("checked method");
            };
            let same_signature = matches!(
                &target.function_kind,
                CppFunctionKind::Method { is_const: target_const, .. } if target_const == is_const
            ) && target.return_type == function.return_type
                && target.parameters.len() == function.parameters.len()
                && target.parameters[1..]
                    .iter()
                    .zip(&function.parameters[1..])
                    .all(|(left, right)| left.value_type == right.value_type);
            if !same_signature
                || !lists(
                    &target.virtual_method.as_ref().unwrap().overridden_by,
                    &function.declaration_id,
                )
            {
                return Err(format!(
                    "C++ override `{}` does not match the virtual method `{}` it overrides",
                    function.name, target.name
                ));
            }
        }
        for overrider in &virtual_method.overridden_by {
            crate::instrumentation::record_deterministic_work(1);
            let target = method(&overrider.declaration_id, &overrider.name)?;
            if !lists(
                &target.virtual_method.as_ref().unwrap().overrides,
                &function.declaration_id,
            ) {
                return Err(format!(
                    "C++ override `{}` does not name the virtual method `{}` it overrides",
                    target.name, function.name
                ));
            }
        }
    }
    Ok(())
}

impl CppFunction {
    /// A pure virtual method is an interface without a body, a method of a
    /// polymorphic record.
    fn validate_pure_virtual(&self, records: &RecordIndex<'_>) -> Result<(), String> {
        let CppFunctionKind::Method {
            record_declaration_id,
            record_name,
            ..
        } = &self.function_kind
        else {
            return Err(format!("C++ pure virtual `{}` must be a method", self.name));
        };
        if !self.body.is_empty() || !self.declared_noexcept {
            return Err(format!(
                "C++ pure virtual `{}` must be a noexcept interface without a body",
                self.name
            ));
        }
        if !validate_record_reference(records, record_declaration_id, record_name)?.polymorphic {
            return Err(format!(
                "C++ pure virtual `{}` must be a method of a polymorphic class",
                self.name
            ));
        }
        if self.return_type == CppType::Void {
            return Ok(());
        }
        require_function_return_type(&self.return_type, records, "function return type")
    }

    /// A generic class template's method or destructor at other type
    /// arguments has its generic body, which is verified: it is only its
    /// interface.
    fn validate_generic_instance(&self, records: &RecordIndex<'_>) -> Result<(), String> {
        let (CppFunctionKind::Method {
            record_declaration_id,
            record_name,
            ..
        }
        | CppFunctionKind::Destructor {
            record_declaration_id,
            record_name,
        }) = &self.function_kind
        else {
            return Err(format!(
                "C++ generic instance `{}` must be a method or destructor",
                self.name
            ));
        };
        if !self.body.is_empty() || !self.declared_noexcept {
            return Err(format!(
                "C++ generic instance `{}` must be a noexcept interface without a body",
                self.name
            ));
        }
        validate_record_reference(records, record_declaration_id, record_name)?;
        if self.return_type == CppType::Void {
            return Ok(());
        }
        require_function_return_type(&self.return_type, records, "function return type")
    }

    /// An axiom has an interface and no body; its record references must
    /// still name checked records.
    fn validate_external(&self, records: &RecordIndex<'_>) -> Result<(), String> {
        if !self.body.is_empty()
            || !self.declared_noexcept
            || self.virtual_method.is_some()
            || self.generic_instance.is_some()
            || !matches!(
                self.function_kind,
                CppFunctionKind::Free
                    | CppFunctionKind::StaticMethod { .. }
                    | CppFunctionKind::Method { .. }
            )
        {
            return Err(format!(
                "external C++ function `{}` must be a noexcept free function or ordinary method without a body",
                self.name
            ));
        }
        if self.return_type == CppType::Void {
            Ok(())
        } else {
            require_function_return_type(&self.return_type, records, "function return type")
        }
    }

    fn validate_axiom(&self, records: &RecordIndex<'_>) -> Result<(), String> {
        if !self.body.is_empty() {
            return Err(format!(
                "C++ standard-library axiom `{}` must be an interface without a body",
                self.name
            ));
        }
        if !self.has_nonthrowing_interface() {
            let name = &self
                .axiom
                .as_ref()
                .expect("validated as an axiom")
                .qualified_name;
            return Err(format!(
                "C++ standard-library function `{name}` must be noexcept or have a nonthrowing catalog contract"
            ));
        }
        match &self.function_kind {
            CppFunctionKind::Constructor {
                record_declaration_id,
                record_name,
            }
            | CppFunctionKind::Destructor {
                record_declaration_id,
                record_name,
            } => validate_record_reference(records, record_declaration_id, record_name).map(|_| ()),
            _ if self.return_type == CppType::Void => Ok(()),
            _ => require_function_return_type(&self.return_type, records, "function return type"),
        }
    }

    // Executable spans are local to this body; alias origins are checked once
    // by metadata validity against the shared locked declaration inventory.
    fn validate(
        &self,
        logical_source: &str,
        alias_sources: &BTreeSet<String>,
        records: &RecordIndex<'_>,
        exceptions_enabled: bool,
        exception_behavior: CppExceptionBehavior,
    ) -> Result<(), String> {
        super::budget::check_function(self)?;
        super::validity::check_function(self, logical_source, alias_sources)?;
        match &self.function_kind {
            CppFunctionKind::Free
            | CppFunctionKind::StaticMethod { .. }
            | CppFunctionKind::Method { .. } => {
                if self.return_type != CppType::Void {
                    require_function_return_type(
                        &self.return_type,
                        records,
                        "function return type",
                    )?;
                }
            }
            CppFunctionKind::Constructor {
                record_declaration_id,
                record_name,
            }
            | CppFunctionKind::Destructor {
                record_declaration_id,
                record_name,
            } => {
                if self.return_type != CppType::Void {
                    return Err(format!(
                        "C++ object operation `{}` must have void artifact return type",
                        self.name
                    ));
                }
                validate_record_reference(records, record_declaration_id, record_name)?;
            }
        }
        if let CppFunctionKind::Method {
            record_declaration_id,
            record_name,
            ..
        } = &self.function_kind
        {
            validate_record_reference(records, record_declaration_id, record_name)?;
        }
        if let CppFunctionKind::StaticMethod {
            record_declaration_id,
            record_name,
        } = &self.function_kind
        {
            // A static declaration has class identity, but no object layout or receiver.
            if record_declaration_id.is_empty()
                || record_name.is_empty()
                || !self.name.starts_with(&format!("{record_name}_"))
            {
                return Err("C++ static helper has a mismatched class identity".into());
            }
            require_function_return_type(&self.return_type, records, "static helper return type")?;
            for parameter in &self.parameters {
                if require_scalar_integer(&parameter.value_type, "static helper parameter").is_err()
                {
                    require_bool(&parameter.value_type, false, "static helper parameter")?;
                }
            }
        }
        if !self.declared_noexcept
            && (!exceptions_enabled
                || matches!(
                    self.function_kind,
                    CppFunctionKind::Constructor { .. } | CppFunctionKind::Destructor { .. }
                ))
        {
            return Err(format!(
                "C++ function `{}` must declare noexcept outside the exception-enabled object-free profile",
                self.name
            ));
        }
        let mut places = ValidationPlaces::new();
        let receiver = self.receiver();
        for parameter in &self.parameters {
            match &parameter.value_type {
                CppType::Boolean { .. } => {
                    require_bool(&parameter.value_type, false, "by-value parameter")?;
                }
                CppType::Integer { .. } | CppType::Enumeration { .. } => {
                    require_scalar_integer(&parameter.value_type, "by-value parameter")?;
                }
                CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                } => {
                    validate_trivial_record_value(records, declaration_id, name)?;
                }
                CppType::LvalueReference { pointee } => {
                    if let CppType::Record {
                        declaration_id,
                        name,
                        ..
                    } = pointee.as_ref()
                    {
                        validate_record_reference(records, declaration_id, name)?;
                    } else {
                        if require_native_pointer_element(pointee, true, "reference pointee")
                            .is_err()
                        {
                            require_const_signed_int64(pointee, "reference pointee")?;
                        }
                    }
                }
                CppType::Pointer { .. }
                    if let Some((declaration_id, name)) =
                        super::scalar::record_pointee(&parameter.value_type) =>
                {
                    validate_record_reference(records, declaration_id, name)?;
                }
                pointer if pointer.is_function_pointer() => {
                    require_function_pointer(&parameter.value_type, "function-pointer parameter")?;
                }
                CppType::Pointer { .. } => {
                    require_native_object_pointer(&parameter.value_type, "pointer parameter")?;
                }
                // A value of a generic template's abstract type argument.
                CppType::Parameter {
                    is_const: false, ..
                } => {}
                _ => {
                    return Err(
                        "the supported C++ parameters are native scalars, supported references/pointers, function pointers, and trivial simple-record values"
                            .into(),
                    );
                }
            }
            if places
                .insert(
                    parameter.declaration_id.clone(),
                    (parameter.name.clone(), parameter.value_type.clone()),
                )
                .is_err()
            {
                return Err(format!(
                    "duplicate C++ parameter declaration identity `{}`",
                    parameter.declaration_id
                ));
            }
            if !receiver.is_some_and(|receiver| std::ptr::eq(receiver, parameter))
                && !places.insert_name(parameter.name.clone())
            {
                return Err(format!("duplicate C++ parameter name `{}`", parameter.name));
            }
        }
        if let CppFunctionKind::Method {
            record_declaration_id,
            record_name,
            is_const,
        } = &self.function_kind
        {
            let Some(receiver) = receiver else {
                return Err("C++ method is missing its receiver declaration".into());
            };
            if !matches!(&receiver.value_type,
                CppType::LvalueReference { pointee } if matches!(pointee.as_ref(),
                    CppType::Record { declaration_id, name, is_const: actual_const }
                    if declaration_id == record_declaration_id && name == record_name && actual_const == is_const))
            {
                return Err(
                    "C++ method has a mismatched receiver identity or const qualification".into(),
                );
            }
        }
        if let CppFunctionKind::Constructor {
            record_declaration_id,
            record_name,
        }
        | CppFunctionKind::Destructor {
            record_declaration_id,
            record_name,
        } = &self.function_kind
        {
            let Some(self_parameter) = receiver else {
                return Err(format!(
                    "C++ object operation `{}` is missing its explicit object parameter",
                    self.name
                ));
            };
            if !matches!(
                &self_parameter.value_type,
                CppType::LvalueReference { pointee }
                    if matches!(
                        pointee.as_ref(),
                        CppType::Record { declaration_id, name, is_const: false }
                            if declaration_id == record_declaration_id && name == record_name
                    )
            ) {
                return Err(format!(
                    "C++ object operation `{}` has an invalid explicit object parameter",
                    self.name
                ));
            }
            if matches!(self.function_kind, CppFunctionKind::Destructor { .. })
                && self.parameters.len() != 1
            {
                return Err(format!(
                    "C++ destructor `{}` cannot have explicit parameters",
                    self.name
                ));
            }
        }
        let mut constructor_field_count = 0;
        if let CppFunctionKind::Constructor {
            record_declaration_id,
            record_name,
        } = &self.function_kind
        {
            let self_parameter = &self.parameters[0];
            let record = validate_record_reference(records, record_declaration_id, record_name)?;
            // A base built by its own constructor comes first; a field-less
            // base without one needs no statement.
            let mut prefix = 0;
            if let Some(base) = &record.base {
                if !record.polymorphic {
                    return Err("C++ constructors with base subobjects remain unsupported".into());
                }
                match self.body.first() {
                    Some(CppStatement::BaseConstruct {
                        object,
                        base: reference,
                        callee,
                        arguments,
                        span,
                    }) => {
                        record.require_constructed_polymorphic_base(base, records)?;
                        let CppType::Record { declaration_id, .. } = &base.value_type else {
                            unreachable!("checked polymorphic base record");
                        };
                        if object.declaration_id != self_parameter.declaration_id
                            || object.name != self_parameter.name
                            || !object.projections.is_empty()
                            || reference.record_declaration_id != *record_declaration_id
                            || reference.base_declaration_id != *declaration_id
                        {
                            return Err(format!(
                                "C++ constructor `{}` has an invalid base initializer",
                                self.name
                            ));
                        }
                        if arguments
                            .iter()
                            .any(|argument| matches!(argument, CppCallArgument::Call { .. }))
                        {
                            return Err(
                                "nested C++ calls in constructor arguments remain unsupported"
                                    .into(),
                            );
                        }
                        validate_call(callee, arguments, span, &places, records, logical_source)?;
                        prefix = 1;
                    }
                    _ => record.require_empty_polymorphic_base(base, records)?,
                }
            }
            if self.body.len() < prefix + record.fields.len() {
                return Err(format!(
                    "C++ constructor `{}` does not initialize every field",
                    self.name
                ));
            }
            constructor_field_count = prefix + record.fields.len();
            for (statement, expected_field) in self.body[prefix..].iter().zip(&record.fields) {
                let (object, field) = match statement {
                    CppStatement::MemberStore {
                        object,
                        field,
                        value,
                        ..
                    } => {
                        if value.references_place(&self_parameter.declaration_id)
                            && !matches!(value, CppExpression::AddressOf { place, .. }
                                if place.declaration_id == self_parameter.declaration_id && !place.projections.is_empty())
                        {
                            return Err(format!(
                                "C++ constructor `{}` has an invalid initializer for field `{}`",
                                self.name, expected_field.name
                            ));
                        }
                        (object, field)
                    }
                    CppStatement::MemberConstruct {
                        object,
                        field,
                        callee,
                        arguments,
                        span,
                    } => {
                        if arguments
                            .iter()
                            .any(|argument| matches!(argument, CppCallArgument::Call { .. }))
                        {
                            return Err(
                                "nested C++ calls in constructor arguments remain unsupported"
                                    .into(),
                            );
                        }
                        let field_type = validate_member_reference(
                            object,
                            field,
                            &places,
                            records,
                            logical_source,
                        )?;
                        if !matches!(
                            field_type,
                            CppType::Record {
                                is_const: false,
                                ..
                            }
                        ) {
                            return Err(
                                "C++ embedded construction requires a mutable record field".into(),
                            );
                        }
                        validate_call(callee, arguments, span, &places, records, logical_source)?;
                        (object, field)
                    }
                    _ => {
                        return Err(format!(
                            "C++ constructor `{}` must begin with member initialization in declaration order",
                            self.name,
                        ));
                    }
                };
                if object.declaration_id != self_parameter.declaration_id
                    || object.name != self_parameter.name
                    || field.record_declaration_id != *record_declaration_id
                    || field.declaration_id != expected_field.declaration_id
                    || field.name != expected_field.name
                    || !object.projections.is_empty()
                {
                    return Err(format!(
                        "C++ constructor `{}` has an invalid initializer for field `{}`",
                        self.name, expected_field.name
                    ));
                }
            }
        }
        // A polymorphic class's destructor ends by running its base's
        // written destructor on the base subobject, and only it does.
        let mut base_destruct_index = None;
        if let Some((
            index,
            CppStatement::BaseDestruct {
                object,
                base: reference,
                callee,
                span,
            },
        )) = self
            .body
            .iter()
            .enumerate()
            .find(|(_, statement)| matches!(statement, CppStatement::BaseDestruct { .. }))
        {
            let CppFunctionKind::Destructor {
                record_declaration_id,
                record_name,
            } = &self.function_kind
            else {
                return Err("C++ base destruction outside a destructor".into());
            };
            let record = validate_record_reference(records, record_declaration_id, record_name)?;
            let self_parameter = &self.parameters[0];
            let base_record = match &record.base {
                Some(CppBase {
                    value_type:
                        CppType::Record {
                            declaration_id,
                            name,
                            ..
                        },
                    ..
                }) if record.polymorphic => {
                    validate_record_reference(records, declaration_id, name)?
                }
                _ => return Err("C++ base destruction needs a polymorphic base".into()),
            };
            if index + 1 != self.body.len()
                || base_record.destructor.is_none()
                || object.declaration_id != self_parameter.declaration_id
                || object.name != self_parameter.name
                || !object.projections.is_empty()
                || reference.record_declaration_id != *record_declaration_id
                || reference.base_declaration_id != base_record.declaration_id
                || base_record
                    .destructor
                    .as_ref()
                    .is_some_and(|destructor| destructor.declaration_id != callee.declaration_id)
            {
                return Err(format!(
                    "C++ destructor `{}` has an invalid base destruction",
                    self.name
                ));
            }
            span.validate(logical_source)?;
            base_destruct_index = Some(index);
        } else if let CppFunctionKind::Destructor {
            record_declaration_id,
            record_name,
        } = &self.function_kind
        {
            let record = validate_record_reference(records, record_declaration_id, record_name)?;
            if let Some(CppBase {
                value_type:
                    CppType::Record {
                        declaration_id,
                        name,
                        ..
                    },
                ..
            }) = &record.base
                && validate_record_reference(records, declaration_id, name)?
                    .destructor
                    .is_some()
            {
                return Err(format!(
                    "C++ destructor `{}` does not run its base's destructor",
                    self.name
                ));
            }
        }
        if self.body.is_empty() {
            return Err("supported C++ function has no executable statements".into());
        }
        validate_return_types(&self.body, &self.return_type)?;
        let mut pending_exception_bodies = vec![self.body.as_slice()];
        while let Some(body) = pending_exception_bodies.pop() {
            for statement in body {
                crate::instrumentation::record_deterministic_work(1);
                match statement {
                    CppStatement::ThrowAggregate { .. }
                        if exception_behavior != CppExceptionBehavior::Typed =>
                    {
                        return Err(
                            "aggregate exceptions require the typed exception profile".into()
                        );
                    }
                    CppStatement::ThrowIosFailure { .. }
                        if !matches!(
                            exception_behavior,
                            CppExceptionBehavior::IosFailure | CppExceptionBehavior::Typed
                        ) =>
                    {
                        return Err(
                            "opaque ios failure requires the ios_failure exception profile".into(),
                        );
                    }
                    CppStatement::If {
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        pending_exception_bodies.push(then_branch);
                        pending_exception_bodies.push(else_branch);
                    }
                    CppStatement::Scope { body, .. } | CppStatement::While { body, .. } => {
                        pending_exception_bodies.push(body)
                    }
                    CppStatement::TryCatchInt32 {
                        try_body, handler, ..
                    } => {
                        pending_exception_bodies.push(try_body);
                        pending_exception_bodies.push(handler);
                    }
                    _ => {}
                }
            }
        }
        if matches!(exception_behavior, CppExceptionBehavior::NormalOnly)
            && sequence_contains_throw(&self.body)
        {
            return Err("throw expressions are outside the normal-only C++ profile".into());
        }
        let mut aggregate_locals = 0;
        let mut destructible_locals = 0usize;
        let mut nested_scopes = 0;
        let mut nested_scope_outer_cleanup_counts = Vec::new();
        let mut has_conditional_cleanup_scope = false;
        let mut has_exception_cleanup_scope = false;
        for (statement_index, statement) in self.body.iter().enumerate() {
            if Some(statement_index) == base_destruct_index {
                // Checked above, with the destructor's record.
                continue;
            }
            if let CppStatement::Declare {
                local,
                initializer,
                span,
            } = statement
            {
                span.validate(logical_source)?;
                local.span.validate(logical_source)?;
                if local.declaration_id.is_empty() || local.name.is_empty() {
                    return Err("C++ local is missing declaration identity".into());
                }
                match &local.value_type {
                    CppType::Integer { .. } | CppType::Enumeration { .. } => {
                        require_scalar_integer(
                            &super::scalar::scalar_value_type(&local.value_type),
                            "automatic local",
                        )?;
                    }
                    pointer if pointer.is_function_pointer() => {
                        require_function_pointer(&local.value_type, "function-pointer local")?;
                    }
                    CppType::Pointer { .. } => {
                        require_object_pointer_value(&local.value_type, "automatic pointer local")?;
                    }
                    CppType::LvalueReference { pointee } => {
                        if let CppType::Record {
                            declaration_id,
                            name,
                            ..
                        } = pointee.as_ref()
                        {
                            validate_record_reference(records, declaration_id, name)?;
                        } else {
                            require_native_pointer_element(
                                pointee,
                                true,
                                "automatic reference local",
                            )?;
                        }
                    }
                    // A value of a generic template's abstract type argument.
                    CppType::Parameter { .. } => {}
                    CppType::Record {
                        declaration_id,
                        name,
                        is_const: false,
                    } => {
                        if has_conditional_cleanup_scope {
                            return Err(format!(
                                "C++ function `{}` cannot combine conditional construction with an outer aggregate object",
                                self.name
                            ));
                        }
                        let record = validate_record_reference(records, declaration_id, name)?;
                        if matches!(initializer, CppInitializer::Constructor { .. }) {
                            record.require_polymorphic_construction_layout(records)?;
                        } else if matches!(initializer, CppInitializer::ConstructionCall { .. }) {
                            record.require_constructor_local_layout()?;
                        } else if record.polymorphic
                            && matches!(initializer, CppInitializer::Aggregate { .. })
                        {
                            record.require_member_initialized_polymorphic_layout(records)?;
                        } else {
                            record.require_flat_local_layout()?;
                        }
                        aggregate_locals += 1;
                        if record.destructor.is_some() {
                            // Built by a constructor, or field by field from
                            // its default member initializers.
                            if !matches!(
                                initializer,
                                CppInitializer::Constructor { .. }
                                    | CppInitializer::Aggregate { .. }
                            ) {
                                return Err(format!(
                                    "C++ local `{}` with nontrivial destruction requires direct constructor or member initialization",
                                    local.name
                                ));
                            }
                            destructible_locals += 1;
                        }
                    }
                    _ => {
                        return Err(
                            "the supported automatic C++ local must be a mutable integer, an int32 lvalue reference, or one simple aggregate object"
                                .into(),
                        );
                    }
                }
                initializer.validate_for_local(
                    &local.value_type,
                    &places,
                    records,
                    logical_source,
                )?;
                if places
                    .insert(
                        local.declaration_id.clone(),
                        (local.name.clone(), local.value_type.clone()),
                    )
                    .is_err()
                {
                    return Err(format!(
                        "duplicate C++ local declaration identity `{}`",
                        local.declaration_id
                    ));
                }
                if !places.insert_name(local.name.clone()) {
                    return Err(format!(
                        "C++ local `{}` shadows another supported place",
                        local.name
                    ));
                }
            } else if let CppStatement::TryCatchInt32 {
                try_body,
                binding,
                handler,
                span,
            } = statement
            {
                if !matches!(exception_behavior, CppExceptionBehavior::ScalarInt32)
                    || !matches!(
                        self.function_kind,
                        CppFunctionKind::Free | CppFunctionKind::StaticMethod { .. }
                    )
                    || destructible_locals != 0
                {
                    return Err(
                        "int32 try/catch requires the scalar exception profile without outer destructible locals".into(),
                    );
                }
                span.validate(logical_source)?;
                binding.span.validate(logical_source)?;
                if binding.declaration_id.is_empty() || binding.name.is_empty() {
                    return Err("C++ catch binding is missing declaration identity".into());
                }
                require_int32(&binding.value_type, false, "catch binding")?;
                binding.value_type.validate_aliases_in(alias_sources)?;
                if places.contains_key(&binding.declaration_id)
                    || places.contains_name(&binding.name)
                {
                    return Err(format!(
                        "C++ catch binding `{}` shadows another supported place",
                        binding.name
                    ));
                }
                if let [
                    CppStatement::Scope {
                        body,
                        cleanups,
                        span,
                    },
                ] = try_body.as_slice()
                {
                    if nested_scopes != 0 || has_exception_cleanup_scope {
                        return Err(format!(
                            "C++ function `{}` may unwind exactly one guard in a try region",
                            self.name
                        ));
                    }
                    if sequence_contains_return(body) {
                        return Err(
                            "the first C++ unwind slice does not support return from a guarded try region".into(),
                        );
                    }
                    if !matches!(body.first(), Some(CppStatement::Declare { .. })) {
                        return Err(
                            "the first C++ unwind slice requires guard construction first in the try region".into(),
                        );
                    }
                    validate_nested_scope(
                        body,
                        cleanups,
                        span,
                        &places,
                        records,
                        logical_source,
                        &self.name,
                    )?;
                    has_exception_cleanup_scope = true;
                } else {
                    for member in try_body {
                        member.validate(&places, records, logical_source)?;
                    }
                }
                let mut handler_places = places.child();
                debug_assert!(!handler_places.contains_name(&binding.name));
                handler_places.insert_name(binding.name.clone());
                let inserted = handler_places.insert(
                    binding.declaration_id.clone(),
                    (binding.name.clone(), binding.value_type.clone()),
                );
                debug_assert!(inserted.is_ok());
                for member in handler {
                    member.validate(&handler_places, records, logical_source)?;
                }
            } else if let CppStatement::Scope {
                body,
                cleanups,
                span,
            } = statement
            {
                if !matches!(self.function_kind, CppFunctionKind::Free) {
                    return Err(
                        "nested C++ scopes are supported only in a free-function body".into(),
                    );
                }
                if has_conditional_cleanup_scope {
                    return Err(format!(
                        "C++ function `{}` cannot combine conditional construction with another cleanup scope",
                        self.name
                    ));
                }
                nested_scopes += 1;
                nested_scope_outer_cleanup_counts.push(destructible_locals);
                validate_nested_scope(
                    body,
                    cleanups,
                    span,
                    &places,
                    records,
                    logical_source,
                    &self.name,
                )?;
            } else if let CppStatement::If {
                condition,
                then_branch,
                else_branch,
                span,
            } = statement
                && matches!(then_branch.as_slice(), [CppStatement::TryCatchInt32 { .. }])
            {
                let [
                    CppStatement::TryCatchInt32 {
                        try_body,
                        binding,
                        handler,
                        span: try_span,
                    },
                ] = then_branch.as_slice()
                else {
                    unreachable!("checked above")
                };
                let [
                    CppStatement::Scope {
                        body,
                        cleanups,
                        span: scope_span,
                    },
                ] = try_body.as_slice()
                else {
                    return Err("conditional guarded try requires one cleanup scope".into());
                };
                if !matches!(exception_behavior, CppExceptionBehavior::ScalarInt32)
                    || !matches!(
                        self.function_kind,
                        CppFunctionKind::Free | CppFunctionKind::StaticMethod { .. }
                    )
                    || !else_branch.is_empty()
                    || nested_scopes != 0
                    || has_conditional_cleanup_scope
                    || has_exception_cleanup_scope
                    || aggregate_locals != 0
                    || destructible_locals != 0
                    || !matches!(
                        handler.as_slice(),
                        [CppStatement::Return { .. } | CppStatement::ReturnCall { .. }]
                    )
                    || !matches!(body.first(), Some(CppStatement::Declare { .. }))
                    || sequence_contains_return(body)
                {
                    return Err(
                        "conditional guarded try requires one guard, a returning int32 handler, and no outer cleanup lifetime".into(),
                    );
                }
                if matches!(condition, CppCondition::Call { .. }) {
                    return Err(
                        "conditional guarded try requires a pure condition to preserve catch scope"
                            .into(),
                    );
                }
                span.validate(logical_source)?;
                try_span.validate(logical_source)?;
                condition.validate(&places, records, logical_source)?;
                require_bool(condition.value_type(), false, "if condition")?;
                binding.span.validate(logical_source)?;
                if binding.declaration_id.is_empty() || binding.name.is_empty() {
                    return Err("C++ catch binding is missing declaration identity".into());
                }
                require_int32(&binding.value_type, false, "catch binding")?;
                binding.value_type.validate_aliases_in(alias_sources)?;
                if places.contains_key(&binding.declaration_id)
                    || places.contains_name(&binding.name)
                {
                    return Err(format!(
                        "C++ catch binding `{}` shadows another supported place",
                        binding.name
                    ));
                }
                validate_nested_scope(
                    body,
                    cleanups,
                    scope_span,
                    &places,
                    records,
                    logical_source,
                    &self.name,
                )?;
                let mut handler_places = places.child();
                debug_assert!(!handler_places.contains_name(&binding.name));
                handler_places.insert_name(binding.name.clone());
                let inserted = handler_places.insert(
                    binding.declaration_id.clone(),
                    (binding.name.clone(), binding.value_type.clone()),
                );
                debug_assert!(inserted.is_ok());
                for member in handler {
                    member.validate(&handler_places, records, logical_source)?;
                }
                nested_scopes += 1;
                nested_scope_outer_cleanup_counts.push(0);
                has_conditional_cleanup_scope = true;
            } else if let CppStatement::If {
                condition,
                then_branch,
                else_branch,
                span,
            } = statement
                && then_branch
                    .iter()
                    .chain(else_branch)
                    .any(|statement| matches!(statement, CppStatement::Scope { .. }))
            {
                if !matches!(self.function_kind, CppFunctionKind::Free) {
                    return Err(
                        "conditional C++ construction is supported only in a free-function body"
                            .into(),
                    );
                }
                if nested_scopes != 0 || has_conditional_cleanup_scope {
                    return Err(format!(
                        "C++ function `{}` may contain exactly one cleanup scope in one if arm",
                        self.name
                    ));
                }
                if aggregate_locals != 0 || destructible_locals != 0 {
                    return Err(format!(
                        "C++ function `{}` cannot combine conditional construction with an outer aggregate object",
                        self.name
                    ));
                }
                let (scope_body, scope_cleanups, scope_span) = match (
                    then_branch.as_slice(),
                    else_branch.as_slice(),
                ) {
                    (
                        [
                            CppStatement::Scope {
                                body,
                                cleanups,
                                span,
                            },
                        ],
                        [],
                    )
                    | (
                        [],
                        [
                            CppStatement::Scope {
                                body,
                                cleanups,
                                span,
                            },
                        ],
                    ) => (body, cleanups, span),
                    _ => {
                        return Err(format!(
                            "C++ function `{}` may conditionally construct an object in exactly one otherwise-empty if arm",
                            self.name
                        ));
                    }
                };
                span.validate(logical_source)?;
                condition.validate(&places, records, logical_source)?;
                require_bool(condition.value_type(), false, "if condition")?;
                nested_scopes += 1;
                nested_scope_outer_cleanup_counts.push(0);
                has_conditional_cleanup_scope = true;
                validate_nested_scope(
                    scope_body,
                    scope_cleanups,
                    scope_span,
                    &places,
                    records,
                    logical_source,
                    &self.name,
                )?;
            } else if let CppStatement::While {
                condition,
                body,
                span,
            } = statement
                && exception_behavior == CppExceptionBehavior::ScalarInt32
                && matches!(
                    self.function_kind,
                    CppFunctionKind::Free | CppFunctionKind::StaticMethod { .. }
                )
                && destructible_locals == 0
            {
                span.validate(logical_source)?;
                condition.validate(&places, records, logical_source)?;
                require_bool(condition.value_type(), false, "while condition")?;
                validate_loop_body(body, &places, records, logical_source, true)?;
            } else {
                if matches!(
                    statement,
                    CppStatement::MemberConstruct { .. } | CppStatement::BaseConstruct { .. }
                ) && statement_index < constructor_field_count
                {
                    // The constructor prefix above checked this exact member.
                    continue;
                }
                statement.validate(&places, records, logical_source)?;
            }
        }
        if nested_scopes != 0
            && aggregate_locals != 0
            && (aggregate_locals != 1
                || destructible_locals != 1
                || nested_scope_outer_cleanup_counts.as_slice() != [1])
        {
            return Err(format!(
                "C++ function `{}` may combine cleanup lifetimes only as one outer destructible object followed by one inner cleanup scope",
                self.name
            ));
        }
        if has_exception_cleanup_scope && nested_scopes != 0 {
            return Err(format!(
                "C++ function `{}` may unwind exactly one guard in a try region",
                self.name
            ));
        }
        if aggregate_locals > 1 && destructible_locals != aggregate_locals {
            return Err(format!(
                "C++ function `{}` may declare multiple aggregate locals only when all require destruction",
                self.name
            ));
        }
        if destructible_locals != 0 {
            let Some(
                CppStatement::ReturnConstruct { .. }
                | CppStatement::ReturnAggregateCall { .. }
                | CppStatement::ReturnRecord { .. }
                | CppStatement::Return { .. }
                | CppStatement::ReturnVoid { .. }
                | CppStatement::ReturnCall { .. },
            ) = self.body.last()
            else {
                return Err(format!(
                    "C++ function `{}` with automatic destruction requires one final return",
                    self.name
                ));
            };
        }
        let lifetimes =
            super::lifetime::LifetimePlan::new(&self.body, |id| records.get(id).copied())?;
        if !self.declared_noexcept
            && matches!(
                exception_behavior,
                CppExceptionBehavior::IosFailure | CppExceptionBehavior::Typed
            )
            && lifetimes.has_destructors()
        {
            return Err("opaque exception profiles require noexcept for functions with automatic destruction; class unwinding remains unsupported".into());
        }
        lifetimes.validate(&self.body, &self.name)?;
        match &self.function_kind {
            CppFunctionKind::Free
            | CppFunctionKind::StaticMethod { .. }
            | CppFunctionKind::Method { .. }
                if self.return_type != CppType::Void && !sequence_always_returns(&self.body) =>
            {
                return Err(
                    "supported non-void C++ function can reach the end without returning".into(),
                );
            }
            CppFunctionKind::Constructor { .. } | CppFunctionKind::Destructor { .. }
                if sequence_contains_return(&self.body) =>
            {
                return Err(
                    "supported C++ constructor/destructor body cannot contain a return statement"
                        .into(),
                );
            }
            _ => {}
        }
        Ok(())
    }
}

impl CppStatement {
    fn validate(
        &self,
        places: &ValidationPlaces<'_>,
        records: &RecordIndex<'_>,
        logical_source: &str,
    ) -> Result<(), String> {
        match self {
            Self::Throw { value, .. }
            | Self::Assume {
                condition: value, ..
            }
            | Self::LibraryAssert {
                condition: value, ..
            } => value.require_pure_context()?,
            Self::Store { pointer, value, .. } => {
                pointer.require_pure_context()?;
                value.require_pure_context()?;
            }
            Self::CallStore { value, .. } => value.require_pure_context()?,
            Self::NewObject { fields, .. } => {
                for field in fields {
                    field.value.require_pure_context()?;
                }
            }
            Self::DeleteObject { pointer, .. } => pointer.require_pure_context()?,
            _ => {}
        }
        match self {
            Self::MemberConstruct { .. } => Err("C++ embedded construction is only supported in the constructor member-initializer prefix".into()),
            Self::BaseConstruct { .. } => Err("C++ base construction is only supported first in a polymorphic class's constructor".into()),
            Self::BaseDestruct { .. } => Err("C++ base destruction is only supported last in a polymorphic class's destructor".into()),
            Self::Unreachable { span } => span.validate(logical_source),
            Self::AssignConstructionCall { target, callee, arguments, value_type, span } => {
                let root = validate_root_reference(target, places, logical_source)?;
                if matches!(root, CppType::Record { is_const: true, .. })
                    || matches!(root, CppType::LvalueReference { pointee } if matches!(pointee.as_ref(), CppType::Record { is_const: true, .. })) {
                    return Err("C++ construction assignment cannot write through a const record".into());
                }
                let (target_type, _) = records.resolve_path(root, &target.projections)?;
                let CppType::Record { declaration_id, name, is_const: false } = target_type else {
                    return Err("C++ construction assignment requires a mutable live record target".into());
                };
                if target_type != value_type {
                    return Err("C++ construction assignment requires the exact nominal result type".into());
                }
                validate_trivial_record_value(records, declaration_id, name)?;
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            Self::TrivialCopy {
                target,
                source,
                span,
            } => {
                span.validate(logical_source)?;
                let target_root = validate_root_reference(target, places, logical_source)?;
                if matches!(target_root, CppType::Record { is_const: true, .. })
                    || matches!(target_root, CppType::LvalueReference { pointee } if matches!(pointee.as_ref(), CppType::Record { is_const: true, .. }))
                {
                    return Err("C++ trivial copy cannot write through a const record".into());
                }
                let source_root = validate_root_reference(source, places, logical_source)?;
                let (target_type, _) = records.resolve_path(target_root, &target.projections)?;
                let (source_type, _) = records.resolve_path(source_root, &source.projections)?;
                let CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                } = target_type
                else {
                    return Err("C++ trivial copy requires a mutable record target".into());
                };
                if !matches!(source_type, CppType::Record { declaration_id: source_id, name: source_name, .. } if source_id == declaration_id && source_name == name)
                {
                    return Err(
                        "C++ trivial copy requires the same nominal source and target record"
                            .into(),
                    );
                }
                validate_trivial_record_value(records, declaration_id, name)?;
                Ok(())
            }
            Self::Declare { .. } => {
                Err("automatic C++ locals are currently supported only in the function body".into())
            }
            Self::NewObject {
                target,
                record,
                fields,
                span,
            } => {
                span.validate(logical_source)?;
                // A local, or a field of a mutable object, `this->head`.
                let root = validate_root_reference(target, places, logical_source)?;
                if matches!(root, CppType::Record { is_const: true, .. })
                    || matches!(root, CppType::LvalueReference { pointee } if matches!(pointee.as_ref(), CppType::Record { is_const: true, .. }))
                {
                    return Err("C++ `new` cannot assign through a const record".into());
                }
                for projection in &target.projections {
                    projection.span().validate(logical_source)?;
                }
                let (target_type, _) = records.resolve_path(root, &target.projections)?;
                let CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                } = record
                else {
                    return Err("C++ `new` allocates a mutable record".into());
                };
                if super::scalar::record_pointee(target_type)
                    != Some((declaration_id.as_str(), name.as_str()))
                {
                    return Err("C++ `new` assigns a pointer to the record it allocates".into());
                }
                validate_aggregate_fields(fields, declaration_id, name, places, records, logical_source)
            }
            Self::DeleteObject { pointer, span } => {
                span.validate(logical_source)?;
                pointer.validate(places, records, logical_source)?;
                if super::scalar::record_pointee(pointer.value_type()).is_none() {
                    return Err("C++ `delete` requires a pointer to a simple record".into());
                }
                Ok(())
            }
            Self::Assign {
                target,
                value,
                span,
            } => {
                span.validate(logical_source)?;
                let target_type = validate_place_reference(target, places, logical_source)?;
                match target_type {
                    CppType::LvalueReference { pointee } => {
                        require_native_pointer_element(pointee, false, "assignment target")?;
                    }
                    CppType::Integer { .. } | CppType::Enumeration { .. } => {
                        require_scalar_integer(target_type, "assignment target")?;
                    }
                    CppType::Pointer { .. } if !target_type.is_function_pointer() => {
                        require_object_pointer_value(target_type, "assignment target")?;
                    }
                    _ => {
                        return Err(
                            "C++ assignment target is not a mutable reference or local".into()
                        );
                    }
                }
                value.validate(places, records, logical_source)?;
                let expected = match target_type {
                    CppType::LvalueReference { pointee } => pointee.as_ref(),
                    value => value,
                };
                if !same_scalar_type(expected, value.value_type()) {
                    return Err("C++ assignment requires matching widths and signedness".into());
                }
                match value.value_type() {
                    CppType::Pointer { .. } => {
                        require_object_pointer_value(value.value_type(), "assignment value")
                    }
                    // A value of an abstract type argument, copied whole.
                    CppType::Parameter {
                        is_const: false, ..
                    } => Ok(()),
                    _ => require_scalar_integer(value.value_type(), "assignment value"),
                }
            }
            Self::Store {
                pointer,
                value,
                span,
            } => {
                span.validate(logical_source)?;
                pointer.validate(places, records, logical_source)?;
                let CppType::Pointer { pointee } = pointer.value_type() else {
                    return Err("C++ store requires a native pointer".into());
                };
                require_native_pointer_element(pointee, false, "store pointer")?;
                value.validate(places, records, logical_source)?;
                if !same_scalar_type(pointee, value.value_type()) {
                    return Err("C++ store must preserve the native pointee type".into());
                }
                Ok(())
            }
            Self::CallStore {
                callee,
                arguments,
                value_type,
                field,
                compound_operator,
                value,
                span,
            } => {
                validate_call(callee, arguments, span, places, records, logical_source)?;
                let CppType::LvalueReference { pointee } = value_type else {
                    return Err("C++ call store requires a returned reference".into());
                };
                let stored_type = if let Some(field) = field {
                    field.span.validate(logical_source)?;
                    let (field_type, _) = records.resolve_returned_field(value_type, field)?;
                    if matches!(pointee.as_ref(), CppType::Record { is_const: true, .. })
                        || Scalar::of(field_type).is_some_and(|scalar| scalar.is_const)
                    {
                        return Err("C++ call store cannot write through a const field or record reference".into());
                    }
                    field_type
                } else {
                    require_native_pointer_element(pointee, false, "call store referent")?;
                    pointee
                };
                if compound_operator.is_some()
                    && (field.is_none()
                        || !matches!(Scalar::mutable_kind(stored_type), Some(ScalarKind::Int32 | ScalarKind::Int64)))
                {
                    return Err("C++ compound call store requires a mutable signed integer field".into());
                }
                value.validate(places, records, logical_source)?;
                if !same_scalar_type(&super::scalar::scalar_value_type(stored_type), value.value_type()) {
                    return Err("C++ call store must preserve the referent's native type".into());
                }
                Ok(())
            }
            Self::MemberStore {
                object,
                field,
                value,
                span,
            } => {
                span.validate(logical_source)?;
                let object_type = validate_root_reference(object, places, logical_source)?;
                if matches!(object_type, CppType::Record { is_const: true, .. })
                    || matches!(object_type, CppType::LvalueReference { pointee } if matches!(pointee.as_ref(), CppType::Record { is_const: true, .. }))
                {
                    return Err(
                        "C++ member store cannot write through a const record reference".into(),
                    );
                }
                let field_type =
                    validate_member_reference(object, field, places, records, logical_source)?;
                value.validate(places, records, logical_source)?;
                if !same_scalar_type(value.value_type(), field_type) {
                    return Err(format!(
                        "C++ member store to `{}` has a mismatched value type",
                        field.name
                    ));
                }
                Ok(())
            }
            Self::ReturnConstruct { callee, arguments, value_type, cleanups, span }
            | Self::ReturnAggregateCall { callee, arguments, value_type, cleanups, span } => {
                validate_call_in_context(callee, arguments, span, places, records, logical_source,
                    matches!(self, Self::ReturnConstruct { .. }), false)?;
                if !matches!(value_type, CppType::Record { is_const: false, .. }) || !cleanups.is_empty() {
                    return Err("C++ construction returns require a mutable record result and no exit cleanup".into());
                }
                require_function_return_type(value_type, records, "construction return value")
            }
            Self::ReturnRecord {
                source,
                value_type,
                cleanups,
                span,
            } => {
                span.validate(logical_source)?;
                require_function_return_type(value_type, records, "record return value")?;
                let root = validate_root_reference(source, places, logical_source)?;
                if matches!(root, CppType::Record { .. }) && source.projections.is_empty() {
                    return Err("C++ record returns from whole automatic objects require copy-elision semantics".into());
                }
                let (source_type, _) = records.resolve_path(root, &source.projections)?;
                if !matches!((source_type, value_type),
                    (CppType::Record { declaration_id: a, name: an, .. },
                     CppType::Record { declaration_id: b, name: bn, is_const: false })
                    if a == b && an == bn)
                {
                    return Err(
                        "C++ record return requires the same nominal source and result record"
                            .into(),
                    );
                }
                for cleanup in cleanups {
                    cleanup.validate(places, records, logical_source)?;
                }
                Ok(())
            }
            Self::Return {
                value,
                cleanups,
                span,
            } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                require_return_value_type(value.value_type(), "return value")?;
                for cleanup in cleanups {
                    cleanup.validate(places, records, logical_source)?;
                }
                Ok(())
            }
            Self::ReturnVoid { cleanups, span } => {
                span.validate(logical_source)?;
                for cleanup in cleanups {
                    cleanup.validate(places, records, logical_source)?;
                }
                Ok(())
            }
            Self::ReturnCall {
                callee,
                arguments,
                value_type,
                conversions,
                cleanups,
                span,
            } => {
                validate_call_in_context(
                    callee, arguments, span, places, records, logical_source, false,
                    arguments.iter().any(CppCallArgument::is_opaque_copy),
                )?;
                validate_scalar_conversions(conversions, value_type, logical_source)?;
                require_return_value_type(value_type, "return-call value")?;
                for cleanup in cleanups {
                    cleanup.validate(places, records, logical_source)?;
                }
                Ok(())
            }
            Self::Assume { condition, span } => {
                span.validate(logical_source)?;
                condition.validate(places, records, logical_source)?;
                require_bool(condition.value_type(), false, "assumption condition")?;
                if !checked_boolean_condition(condition, places, false) {
                    return Err("C++ __builtin_assume requires a total scalar condition without memory reads or side effects".into());
                }
                Ok(())
            }
            Self::LibraryAssert {
                condition,
                contract,
                metadata,
                specialization,
                span,
            } => {
                validate_library_assertion_metadata(contract, metadata, specialization)?;
                span.validate(logical_source)?;
                condition.validate(places, records, logical_source)?;
                require_bool(condition.value_type(), false, "library assertion condition")?;
                if !checked_boolean_condition(condition, places, true) {
                    return Err("C++ library assertion requires a supported scalar condition without side effects or partial arithmetic; field reads require normal memory authority".into());
                }
                Ok(())
            }
            Self::ThrowAggregate { value_type, fields, span } => {
                span.validate(logical_source)?;
                let CppType::Record { declaration_id, name, is_const: false } = value_type else {
                    return Err("aggregate exception requires an unqualified record value".into());
                };
                let record = validate_record_reference(records, declaration_id, name)?;
                record.require_flat_local_layout()?;
                if record.destructor.is_some() || record.polymorphic || record.base.is_some() {
                    return Err("aggregate exceptions require trivial destruction and no bases".into());
                }
                if record.fields.iter().any(|field| Scalar::of(&field.value_type).is_none()) {
                    return Err("aggregate exception fields must have supported scalar value types".into());
                }
                validate_aggregate_fields(fields, declaration_id, name, places, records, logical_source)
            }
            Self::ThrowIosFailure { constructor, declaration_file, message, span } => {
                constructor.validate()?;
                span.validate(logical_source)?;
                if constructor.kind != CppLibraryAssertionKind::OpaqueExceptionConstructor
                    || declaration_file.is_empty()
                    || declaration_file.len() > 4096
                    || message.len() > 4096
                    || !message.bytes().all(|b| b.is_ascii() && b != 0)
                {
                    return Err("invalid pinned opaque ios failure construction".into());
                }
                Ok(())
            }
            Self::Throw { value, span } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                require_int32(value.value_type(), false, "exception payload")
            }
            Self::TryCatchInt32 { .. } => {
                Err("nested C++ try/catch is outside the scalar int32 profile".into())
            }
            Self::Scope { .. } => Err(
                "the supported C++ slice permits one nested scope directly in a free-function body"
                    .into(),
            ),
            Self::If {
                condition,
                then_branch,
                else_branch,
                span,
            } => {
                span.validate(logical_source)?;
                condition.validate(places, records, logical_source)?;
                require_bool(condition.value_type(), false, "if condition")?;
                for statement in then_branch.iter().chain(else_branch) {
                    statement.validate(places, records, logical_source)?;
                }
                Ok(())
            }
            Self::While {
                condition,
                body,
                span,
            } => {
                span.validate(logical_source)?;
                condition.validate(places, records, logical_source)?;
                require_bool(condition.value_type(), false, "while condition")?;
                validate_loop_body(body, places, records, logical_source, false)
            }
            Self::Call { callee, arguments, span } => validate_call_in_context(
                callee, arguments, span, places, records, logical_source, false, true,
            ),
        }
    }
}

impl CppCleanup {
    fn validate(
        &self,
        places: &ValidationPlaces<'_>,
        records: &RecordIndex<'_>,
        logical_source: &str,
    ) -> Result<(), String> {
        match self {
            Self::Destructor {
                object,
                callee,
                span,
            } => {
                span.validate(logical_source)?;
                callee.span.validate(logical_source)?;
                let CppType::Record {
                    declaration_id,
                    name,
                    ..
                } = validate_place_reference(object, places, logical_source)?
                else {
                    return Err("C++ destructor cleanup must name a record object".into());
                };
                let record = validate_record_reference(records, declaration_id, name)?;
                let Some(destructor) = &record.destructor else {
                    return Err(format!(
                        "C++ cleanup names trivially destructible record `{}`",
                        record.name
                    ));
                };
                if destructor.declaration_id != callee.declaration_id
                    || destructor.name != callee.name
                {
                    return Err(format!(
                        "C++ cleanup for `{}` names the wrong destructor",
                        object.name
                    ));
                }
                Ok(())
            }
        }
    }
}

impl CppInitializer {
    fn validate_for_local(
        &self,
        local_type: &CppType,
        places: &ValidationPlaces<'_>,
        records: &RecordIndex<'_>,
        logical_source: &str,
    ) -> Result<(), String> {
        match self {
            Self::Value { value } => value.require_pure_context()?,
            Self::Aggregate { fields, .. } => {
                for field in fields {
                    field.value.require_pure_context()?;
                }
            }
            _ => {}
        }
        if matches!(self, Self::Uninitialized)
            && Scalar::of(local_type).is_some_and(|scalar| scalar.is_const)
        {
            return Err("const automatic scalars require an initializer".into());
        }
        let scalar_type = super::scalar::scalar_value_type(local_type);
        let local_type = &scalar_type;
        match (self, local_type) {
            (Self::Uninitialized, CppType::Integer { .. } | CppType::Enumeration { .. }) => {
                require_scalar_integer(local_type, "uninitialized automatic local")
            }
            (
                Self::ConstructionCall {
                    callee,
                    arguments,
                    span,
                },
                CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                },
            ) => {
                validate_trivial_record_value(records, declaration_id, name)?;
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            (Self::Value { value }, CppType::LvalueReference { .. }) => {
                value.validate(places, records, logical_source)?;
                if !same_scalar_type(local_type, value.value_type()) {
                    return Err(
                        "C++ reference local initializer changed its native reference type".into(),
                    );
                }
                Ok(())
            }
            (
                Self::Call {
                    callee,
                    arguments,
                    conversions,
                    span,
                },
                CppType::LvalueReference { .. },
            ) => {
                if !conversions.is_empty() {
                    return Err(
                        "C++ reference local call capture cannot convert the referent".into(),
                    );
                }
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            // A function-pointer local holds `&f` or another pointer's value.
            (Self::Value { value }, pointer) if pointer.is_function_pointer() => {
                if !matches!(
                    value,
                    CppExpression::FunctionAddress { .. } | CppExpression::Load { .. }
                ) {
                    return Err(
                        "a C++ function-pointer local is initialized by `&f` or another pointer"
                            .into(),
                    );
                }
                value.validate(places, records, logical_source)?;
                if !same_function_pointer_type(local_type, value.value_type()) {
                    return Err("C++ function-pointer initializer changed the pointer type".into());
                }
                Ok(())
            }
            (Self::Value { value }, CppType::Pointer { .. }) => {
                value.validate(places, records, logical_source)?;
                require_object_pointer_value(local_type, "automatic pointer initializer")?;
                if !same_scalar_type(local_type, value.value_type()) {
                    return Err("C++ pointer initializer changed pointee identity".into());
                }
                Ok(())
            }
            (Self::Value { value }, CppType::Integer { .. } | CppType::Enumeration { .. }) => {
                value.validate(places, records, logical_source)?;
                if !same_scalar_type(local_type, value.value_type()) {
                    return Err(
                        "C++ local initializer requires matching widths and signedness".into(),
                    );
                }
                require_scalar_integer(value.value_type(), "local initializer")
            }
            // A copy of a value of an abstract type argument.
            (Self::Value { value }, CppType::Parameter { .. }) => {
                value.validate(places, records, logical_source)?;
                if !same_scalar_type(local_type, value.value_type()) {
                    return Err("C++ abstract type local initializer changed its type".into());
                }
                Ok(())
            }
            (
                Self::Call {
                    callee,
                    arguments,
                    conversions,
                    span,
                },
                CppType::Integer { .. } | CppType::Enumeration { .. } | CppType::Pointer { .. },
            ) => {
                validate_call_in_context(
                    callee,
                    arguments,
                    span,
                    places,
                    records,
                    logical_source,
                    false,
                    arguments.iter().any(CppCallArgument::is_opaque_copy),
                )?;
                validate_scalar_conversions(conversions, local_type, logical_source)
            }
            (
                Self::Aggregate { fields, span },
                CppType::Record {
                    declaration_id,
                    name,
                    ..
                },
            ) => {
                span.validate(logical_source)?;
                validate_aggregate_fields(
                    fields,
                    declaration_id,
                    name,
                    places,
                    records,
                    logical_source,
                )
            }
            (
                Self::Constructor {
                    callee,
                    arguments,
                    span,
                },
                CppType::Record { .. },
            ) => {
                if arguments
                    .iter()
                    .any(|argument| matches!(argument, CppCallArgument::Call { .. }))
                {
                    return Err(
                        "nested C++ calls in constructor arguments remain unsupported".into(),
                    );
                }
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            (Self::Aggregate { .. }, _) => {
                Err("C++ aggregate initializer requires a supported record local".into())
            }
            (Self::Constructor { .. }, _) => {
                Err("C++ constructor initializer requires a supported record local".into())
            }
            (_, CppType::Record { .. }) => Err(
                "C++ record local requires direct aggregate or constructor initialization".into(),
            ),
            _ => Err("unsupported C++ local initializer".into()),
        }
    }
}

fn validate_call(
    callee: &CppFunctionReference,
    arguments: &[CppCallArgument],
    span: &CppSpan,
    places: &ValidationPlaces<'_>,
    records: &RecordIndex<'_>,
    logical_source: &str,
) -> Result<(), String> {
    validate_call_in_context(
        callee,
        arguments,
        span,
        places,
        records,
        logical_source,
        false,
        false,
    )
}

// Observer contracts make their evaluations invariant across sibling reads.
// Ordinary calls admit direct observers beside stable scalar values and a
// receiver place. Returned construction also admits composed observer values.
fn validate_call_in_context(
    callee: &CppFunctionReference,
    arguments: &[CppCallArgument],
    span: &CppSpan,
    places: &ValidationPlaces<'_>,
    records: &RecordIndex<'_>,
    logical_source: &str,
    returned_construction: bool,
    record_temporaries: bool,
) -> Result<(), String> {
    let has_record_temporaries = arguments.iter().any(CppCallArgument::is_record_temporary);
    if has_record_temporaries && !record_temporaries {
        return Err(
            "C++ record temporaries require one nonthrowing statement call full expression".into(),
        );
    }
    let observer_values = arguments.iter().any(|argument| match argument {
        CppCallArgument::Value { value } if returned_construction => value.contains_observer(),
        CppCallArgument::Value { value } => observer_argument(value),
        _ => false,
    });
    if observer_values
        && arguments
            .iter()
            .enumerate()
            .any(|(index, argument)| match argument {
                CppCallArgument::Value { .. } if returned_construction => false,
                CppCallArgument::Value { value } => {
                    !observer_argument(value) && !stable_scalar_argument(value, places)
                }
                CppCallArgument::Reference { .. } => returned_construction || index != 0,
                _ => true,
            })
    {
        return Err(if returned_construction {
            "C++ returned-constructor expression observers require value-only arguments".into()
        } else {
            "C++ observer arguments require direct observers and stable siblings".into()
        });
    }
    let nested_calls = arguments
        .iter()
        .filter(|argument| {
            matches!(
                argument,
                CppCallArgument::Call { .. } | CppCallArgument::Construct { .. }
            )
        })
        .count();
    let isolated = arguments
        .iter()
        .find_map(|argument| match argument {
            CppCallArgument::Call { arguments, .. } => Some(scalar_only_arguments(arguments)),
            _ => None,
        })
        .unwrap_or(false);
    if nested_calls > 1
        || (nested_calls == 1
            && arguments
                .iter()
                .enumerate()
                .any(|(index, argument)| match argument {
                    CppCallArgument::Call { .. } | CppCallArgument::Construct { .. } => false,
                    CppCallArgument::Value { value } => {
                        !stable_scalar_argument(value, places)
                            && !(isolated && field_scalar_argument(value))
                    }
                    CppCallArgument::Reference { place } => {
                        !has_record_temporaries || index != 0 || !place.projections.is_empty()
                    }
                    CppCallArgument::RecordCopy { .. } => has_record_temporaries,
                }))
    {
        return Err("nested C++ call arguments require one call and order-independent scalar siblings to preserve evaluation order".into());
    }
    span.validate(logical_source)?;
    callee.span.validate(logical_source)?;
    if callee.declaration_id.is_empty() || callee.name.is_empty() {
        return Err("C++ call is missing resolved declaration identity".into());
    }
    for argument in arguments {
        if observer_values && let CppCallArgument::Value { value } = argument {
            value.validate(places, records, logical_source)?;
        } else {
            argument.validate(places, records, logical_source)?;
        }
    }
    Ok(())
}

fn observer_argument(value: &CppExpression) -> bool {
    let value = match value {
        CppExpression::VoidPointerCast { value, .. } => value.as_ref(),
        _ => value,
    };
    matches!(
        value,
        CppExpression::ObserverCall {
            returned_member: None,
            reference_load: None,
            ..
        }
    )
}

// No pointer or reference crosses this call boundary, and no input is another
// call. Mutable globals and external calls are not admitted by
// this profile, so reachable code cannot acquire an alias to caller storage.
fn scalar_only_arguments(arguments: &[CppCallArgument]) -> bool {
    arguments.iter().all(|argument| {
        crate::instrumentation::record_deterministic_work(1);
        match argument {
            CppCallArgument::Value { value } => Scalar::of(value.value_type()).is_some(),
            CppCallArgument::Call { .. }
            | CppCallArgument::Construct { .. }
            | CppCallArgument::Reference { .. }
            | CppCallArgument::RecordCopy { .. } => false,
        }
    })
}

pub(super) fn field_scalar_argument(expression: &CppExpression) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        CppExpression::MemberLoad { value_type, .. } => Scalar::of(value_type).is_some(),
        CppExpression::LogicalNot { value, .. }
        | CppExpression::IntegralCast { value, .. }
        | CppExpression::EnumCast { value, .. }
        | CppExpression::PointerQualification { value, .. }
        | CppExpression::BytePointerCast { value, .. } => field_scalar_argument(value),
        _ => false,
    }
}

// A sibling must be total and invariant across the nested call. Scalar
// locals and by-value parameters cannot have their address taken in this
// profile. References, pointers, field reads and checked arithmetic do not
// meet this condition, even when their expression syntax has no side effects.
fn stable_scalar_argument(expression: &CppExpression, places: &ValidationPlaces<'_>) -> bool {
    match expression {
        CppExpression::IntegerLiteral { .. }
        | CppExpression::RuntimeConstantEvaluation { .. }
        | CppExpression::CompilerConstant { .. }
        | CppExpression::ConstantReference { .. } => true,
        CppExpression::Load { place, .. } => matches!(
            places.get(&place.declaration_id),
            Some((
                _,
                CppType::Integer { .. } | CppType::Enumeration { .. } | CppType::Boolean { .. }
            ))
        ),
        CppExpression::LogicalNot { value, .. }
        | CppExpression::IntegralCast { value, .. }
        | CppExpression::EnumCast { value, .. }
        | CppExpression::PointerQualification { value, .. }
        | CppExpression::BytePointerCast { value, .. } => stable_scalar_argument(value, places),
        _ => false,
    }
}

fn checked_boolean_condition(
    expression: &CppExpression,
    places: &ValidationPlaces<'_>,
    field_reads: bool,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        CppExpression::LogicalNot { value, .. } => {
            checked_boolean_condition(value, places, field_reads)
        }
        CppExpression::Binary {
            operator: CppBinaryOperator::LogicalAnd,
            left,
            right,
            ..
        } => {
            checked_boolean_condition(left, places, field_reads)
                && checked_boolean_condition(right, places, field_reads)
        }
        CppExpression::Binary {
            operator:
                CppBinaryOperator::Equal
                | CppBinaryOperator::NotEqual
                | CppBinaryOperator::LessThan
                | CppBinaryOperator::GreaterThan
                | CppBinaryOperator::LessEqual
                | CppBinaryOperator::GreaterEqual,
            left,
            right,
            ..
        } => {
            (stable_scalar_argument(left, places) || (field_reads && field_scalar_argument(left)))
                && (stable_scalar_argument(right, places)
                    || (field_reads && field_scalar_argument(right)))
        }
        CppExpression::IntegralCast {
            value,
            value_type: CppType::Boolean { .. },
            ..
        } => checked_boolean_condition(value, places, field_reads),
        _ => {
            stable_scalar_argument(expression, places)
                || (field_reads && field_scalar_argument(expression))
        }
    }
}

impl CppCallArgument {
    pub(super) fn is_opaque_copy(&self) -> bool {
        matches!(
            self,
            Self::Construct {
                opaque_copy: true,
                ..
            }
        )
    }

    pub(super) fn is_record_temporary(&self) -> bool {
        matches!(
            self,
            Self::Construct { .. }
                | Self::Call {
                    value_type: CppType::Record { .. },
                    ..
                }
        )
    }

    fn validate(
        &self,
        places: &ValidationPlaces<'_>,
        records: &RecordIndex<'_>,
        logical_source: &str,
    ) -> Result<(), String> {
        match self {
            Self::RecordCopy {
                place,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                let root = validate_root_reference(place, places, logical_source)?;
                for projection in &place.projections {
                    projection.span().validate(logical_source)?;
                }
                let (actual, _) = resolve_reference_type(root, place, records)?;
                let (
                    CppType::Record {
                        declaration_id,
                        name,
                        is_const: false,
                    },
                    CppType::Record {
                        declaration_id: actual_id,
                        name: actual_name,
                        ..
                    },
                ) = (value_type, actual)
                else {
                    return Err(
                        "C++ by-value record argument requires a trivial record lvalue copy".into(),
                    );
                };
                if declaration_id != actual_id || name != actual_name {
                    return Err("C++ by-value record copy has mismatched nominal identity".into());
                }
                validate_trivial_record_value(records, declaration_id, name)
            }
            Self::Call {
                callee,
                arguments,
                value_type,
                span,
            } => {
                if let CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                } = value_type
                {
                    validate_trivial_record_value(records, declaration_id, name)?;
                    return validate_call_in_context(
                        callee,
                        arguments,
                        span,
                        places,
                        records,
                        logical_source,
                        false,
                        true,
                    );
                }
                if require_scalar_integer(value_type, "nested-call value").is_err()
                    && require_object_pointer_value(value_type, "nested-call value").is_err()
                {
                    require_bool(value_type, false, "nested-call value")?;
                }
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            Self::Construct {
                callee,
                arguments,
                value_type,
                span,
                opaque_copy,
            } => {
                let CppType::Record {
                    declaration_id,
                    name,
                    is_const: false,
                } = value_type
                else {
                    return Err(
                        "C++ temporary construction requires a mutable trivial record".into(),
                    );
                };
                validate_trivial_record_value(records, declaration_id, name)?;
                if *opaque_copy {
                    if !matches!(arguments.as_slice(), [Self::Reference { .. }]) {
                        return Err("C++ opaque copy construction requires a single lvalue reference argument".into());
                    }
                } else if arguments
                    .iter()
                    .any(|argument| !matches!(argument, Self::Value { .. }))
                {
                    return Err("C++ temporary constructor arguments require pure values".into());
                }
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            Self::Value { value } => {
                value.require_pure_context()?;
                value.validate(places, records, logical_source)
            }
            Self::Reference { place } => {
                let root = validate_root_reference(place, places, logical_source)?;
                for projection in &place.projections {
                    projection.span().validate(logical_source)?;
                }
                let (value_type, _) = resolve_reference_type(root, place, records)?;
                if let CppType::Record {
                    declaration_id,
                    name,
                    ..
                } = value_type
                {
                    validate_record_reference(records, declaration_id, name)?;
                    return Ok(());
                }
                // A scalar local, `int out`, bound to a native reference
                // parameter: its address, as `&out` would be.
                if !place.projections.is_empty()
                    || matches!(
                        root,
                        CppType::LvalueReference { .. } | CppType::Integer { .. }
                    )
                {
                    require_native_pointer_element(value_type, true, "call reference argument")
                } else {
                    Err("C++ reference argument does not name a supported reference".into())
                }
            }
        }
    }
}

impl CppExpression {
    fn contains_observer(&self) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::ObserverCall { .. } => true,
            Self::LogicalNot { value, .. }
            | Self::IntegralCast { value, .. }
            | Self::EnumCast { value, .. }
            | Self::PointerQualification { value, .. }
            | Self::VoidPointerCast { value, .. }
            | Self::BytePointerCast { value, .. }
            | Self::ReferenceBinding { address: value, .. }
            | Self::Dereference { pointer: value, .. } => value.contains_observer(),
            Self::Binary { left, right, .. } => {
                left.contains_observer() || right.contains_observer()
            }
            _ => false,
        }
    }
    fn require_pure_context(&self) -> Result<(), String> {
        if self.contains_observer() {
            Err(
                "C++ expression observers require a normalized return, condition, or member store"
                    .into(),
            )
        } else {
            Ok(())
        }
    }
    // Only a closed, typed Boolean conversion participates in return analysis.
    // The selected constexpr arm is retained as an ordinary constant if; an
    // unknown runtime condition must still return on both paths.
    fn constant_boolean(&self) -> Option<bool> {
        let Self::IntegralCast {
            value,
            value_type: CppType::Boolean { .. },
            ..
        } = self
        else {
            return None;
        };
        match value.as_ref() {
            Self::CompilerConstant { value, .. } | Self::IntegerLiteral { value, .. } => {
                match value.as_str() {
                    "0" => Some(false),
                    "1" => Some(true),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    pub(crate) fn value_type(&self) -> &CppType {
        match self {
            Self::ObserverCall { value_type, .. }
            | Self::IntegerLiteral { value_type, .. }
            | Self::NullPointer { value_type, .. }
            | Self::RuntimeConstantEvaluation { value_type, .. }
            | Self::LogicalNot { value_type, .. }
            | Self::CompilerConstant { value_type, .. }
            | Self::ConstantReference { value_type, .. }
            | Self::Load { value_type, .. }
            | Self::AddressOf { value_type, .. }
            | Self::ReferenceBinding { value_type, .. }
            | Self::Dereference { value_type, .. }
            | Self::MemberLoad { value_type, .. }
            | Self::IntegralCast { value_type, .. }
            | Self::EnumCast { value_type, .. }
            | Self::PointerQualification { value_type, .. }
            | Self::VoidPointerCast { value_type, .. }
            | Self::BytePointerCast { value_type, .. }
            | Self::FunctionAddress { value_type, .. }
            | Self::ClosureInstance { value_type, .. }
            | Self::Binary { value_type, .. } => value_type,
        }
    }

    fn references_place(&self, declaration_id: &str) -> bool {
        match self {
            Self::ObserverCall { arguments, .. } => arguments
                .iter()
                .any(|argument| argument.references_place(declaration_id)),
            Self::IntegerLiteral { .. }
            | Self::NullPointer { .. }
            | Self::RuntimeConstantEvaluation { .. }
            | Self::CompilerConstant { .. }
            | Self::FunctionAddress { .. }
            | Self::ConstantReference { .. } => false,
            Self::ClosureInstance { captures, .. } => captures
                .iter()
                .any(|capture| capture.references_place(declaration_id)),
            Self::Load { place, .. } | Self::AddressOf { place, .. } => {
                place.declaration_id == declaration_id
            }
            Self::Dereference { pointer, .. }
            | Self::ReferenceBinding {
                address: pointer, ..
            }
            | Self::LogicalNot { value: pointer, .. }
            | Self::IntegralCast { value: pointer, .. }
            | Self::EnumCast { value: pointer, .. }
            | Self::PointerQualification { value: pointer, .. }
            | Self::VoidPointerCast { value: pointer, .. }
            | Self::BytePointerCast { value: pointer, .. } => {
                pointer.references_place(declaration_id)
            }
            Self::MemberLoad { object, .. } => object.declaration_id == declaration_id,
            Self::Binary { left, right, .. } => {
                left.references_place(declaration_id) || right.references_place(declaration_id)
            }
        }
    }

    fn validate(
        &self,
        places: &ValidationPlaces<'_>,
        records: &RecordIndex<'_>,
        logical_source: &str,
    ) -> Result<(), String> {
        match self {
            Self::RuntimeConstantEvaluation { value_type, span } => {
                require_bool(value_type, false, "runtime constant-evaluation result")?;
                span.validate(logical_source)
            }
            // The function is resolved, and its signature matched against
            // this type, with the reachable call graph.
            Self::FunctionAddress {
                function,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                function.span.validate(logical_source)?;
                if function.declaration_id.is_empty()
                    || function.name.is_empty()
                    || function.through_pointer
                {
                    return Err("C++ function address is missing its function's identity".into());
                }
                require_function_pointer(value_type, "function address")
            }
            // A closure creation names the lambda's call operator, resolved
            // with the reachable call graph, and the scalar values it
            // captures.
            Self::ClosureInstance {
                function,
                captures,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                function.span.validate(logical_source)?;
                if function.declaration_id.is_empty()
                    || function.name.is_empty()
                    || function.through_pointer
                    || captures.is_empty()
                {
                    return Err("C++ closure creation is missing its lambda or captures".into());
                }
                require_function_pointer(value_type, "closure creation")?;
                for capture in captures {
                    require_integral_scalar(capture.value_type(), "closure capture")?;
                    capture.validate(places, records, logical_source)?;
                }
                Ok(())
            }
            Self::LogicalNot {
                value,
                value_type,
                span,
            } => {
                require_bool(value_type, false, "logical-not result")?;
                if matches!(value.value_type(), CppType::Enumeration { .. }) {
                    return Err("C++ scoped enum truth conversion requires an explicit cast".into());
                }
                require_integral_scalar(value.value_type(), "logical-not operand")?;
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)
            }
            Self::ObserverCall {
                callee,
                arguments,
                value_type,
                returned_member,
                reference_load,
                span,
            } => {
                if let Some(reference_type) = reference_load {
                    if returned_member.is_some() {
                        return Err("C++ observer cannot both load a scalar reference and read a returned member".into());
                    }
                    validate_reference_load(reference_type, value_type)?;
                }
                if let Some(member) = returned_member {
                    member.field.span.validate(logical_source)?;
                    let (field_type, _) =
                        records.resolve_returned_field(&member.reference_type, &member.field)?;
                    if !same_scalar_type(&super::scalar::scalar_value_type(field_type), value_type)
                    {
                        return Err(
                            "C++ record-reference field read must preserve the field value type"
                                .into(),
                        );
                    }
                }
                require_return_value_type(value_type, "expression observer result")?;
                if callee.through_pointer
                    || matches!(value_type, CppType::Void | CppType::LvalueReference { .. })
                {
                    return Err(
                        "C++ expression observers require a direct scalar value call".into(),
                    );
                }
                validate_call(callee, arguments, span, places, records, logical_source)
            }
            Self::IntegerLiteral {
                value,
                value_type,
                span,
            }
            | Self::CompilerConstant {
                value,
                value_type,
                span,
            } => {
                if matches!(value_type, CppType::Enumeration { .. }) {
                    return Err("C++ enum numeric constants require an explicit enum cast".into());
                }
                require_scalar_integer(value_type, "integer constant type")?;
                let valid = Scalar::mutable_kind(value_type)
                    .and_then(|kind| kind.parse_literal(value))
                    .is_some();
                if !valid {
                    return Err(format!("unsupported C++ integer constant `{value}`"));
                }
                span.validate(logical_source)
            }
            Self::NullPointer { value_type, span } => {
                require_object_pointer_value(value_type, "null pointer literal")?;
                span.validate(logical_source)
            }
            Self::ConstantReference {
                constant,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                constant.span.validate(logical_source)?;
                if constant.declaration_id.is_empty() || constant.name.is_empty() {
                    return Err("C++ constant reference is missing declaration identity".into());
                }
                require_native_constant_type(value_type, false, "constant reference type")
            }
            Self::Load {
                place,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                let place_type = validate_place_reference(place, places, logical_source)?;
                match place_type {
                    // A pointer's value is read only to pass it on, as a call
                    // argument of the same function-pointer type.
                    pointer if pointer.is_function_pointer() => {
                        if same_function_pointer_type(place_type, value_type) {
                            Ok(())
                        } else {
                            Err("C++ function-pointer load changed the pointer type".into())
                        }
                    }
                    CppType::LvalueReference { pointee } => {
                        if require_native_pointer_element(pointee, true, "loaded reference pointee")
                            .is_ok()
                        {
                            if same_scalar_type(
                                &super::scalar::scalar_value_type(pointee),
                                value_type,
                            ) {
                                Ok(())
                            } else {
                                Err("C++ reference load changed the referent type".into())
                            }
                        } else {
                            require_signed_int64(pointee, true, "loaded reference pointee")?;
                            require_signed_int64(value_type, false, "loaded value type")
                        }
                    }
                    CppType::Boolean { .. } => {
                        require_bool(place_type, false, "loaded parameter")?;
                        require_bool(value_type, false, "loaded value type")
                    }
                    CppType::Integer { .. } | CppType::Enumeration { .. } => {
                        let scalar_type = super::scalar::scalar_value_type(place_type);
                        require_scalar_integer(&scalar_type, "loaded scalar")?;
                        if !same_scalar_type(&scalar_type, value_type) {
                            return Err(
                                "C++ scalar load requires matching widths and signedness".into()
                            );
                        }
                        require_scalar_integer(value_type, "loaded value type")
                    }
                    CppType::Pointer { .. } => {
                        require_object_pointer_value(place_type, "loaded pointer parameter")?;
                        require_object_pointer_value(value_type, "loaded pointer value type")?;
                        if !same_scalar_type(place_type, value_type) {
                            return Err("C++ pointer load changed pointee type".into());
                        }
                        Ok(())
                    }
                    // A value of an abstract type argument is copied whole.
                    CppType::Parameter { .. } => {
                        if same_scalar_type(
                            &super::scalar::scalar_value_type(place_type),
                            value_type,
                        ) {
                            Ok(())
                        } else {
                            Err("C++ abstract type load changed the type".into())
                        }
                    }
                    CppType::Array { .. } => Err("C++ arrays cannot be loaded or copied".into()),
                    CppType::Record { .. } => {
                        Err("C++ record values cannot be loaded or copied".into())
                    }
                    CppType::Function { .. } => {
                        Err("C++ functions have no direct object load".into())
                    }
                    CppType::Void | CppType::ConstVoid => {
                        Err("C++ void values cannot be loaded".into())
                    }
                }
            }
            Self::AddressOf {
                place,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                if !place.projections.is_empty() {
                    let root = validate_root_reference(place, places, logical_source)?;
                    for projection in &place.projections {
                        projection.span().validate(logical_source)?;
                    }
                    let (field_type, root_const) = resolve_reference_type(root, place, records)?;
                    if let CppType::Record {
                        declaration_id,
                        name,
                        ..
                    } = field_type
                    {
                        validate_record_reference(records, declaration_id, name)?;
                    } else {
                        require_native_pointer_element(
                            field_type,
                            false,
                            "addressed record field",
                        )?;
                    }
                    let mut effective_type = field_type.clone();
                    if let CppType::Integer { is_const, .. }
                    | CppType::Enumeration { is_const, .. }
                    | CppType::Record { is_const, .. } = &mut effective_type
                    {
                        *is_const |= root_const;
                    }
                    let CppType::Pointer { pointee } = value_type else {
                        return Err("C++ field address result must be a pointer".into());
                    };
                    if !same_scalar_type(&effective_type, pointee) {
                        return Err("C++ field address changed type or const qualification".into());
                    }
                    return Ok(());
                }
                let object_type = validate_place_reference(place, places, logical_source)?;
                let pointee = match object_type {
                    CppType::LvalueReference { pointee } => pointee.as_ref(),
                    CppType::Integer { .. }
                    | CppType::Enumeration { .. }
                    | CppType::Record { .. } => object_type,
                    _ => return Err("C++ address-of requires a native scalar object".into()),
                };
                if let CppType::Record {
                    declaration_id,
                    name,
                    ..
                } = pointee
                {
                    validate_record_reference(records, declaration_id, name)?;
                } else {
                    require_native_pointer_element(pointee, true, "addressed object type")?;
                }
                let CppType::Pointer { pointee: result } = value_type else {
                    return Err("C++ address-of result must be a pointer".into());
                };
                if !same_scalar_type(pointee, result) {
                    return Err("C++ address-of changed referent type or qualification".into());
                }
                Ok(())
            }
            Self::ReferenceBinding {
                address,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                address.validate(places, records, logical_source)?;
                let CppType::LvalueReference { pointee } = value_type else {
                    return Err("C++ reference binding requires a reference result type".into());
                };
                if let CppType::Record {
                    declaration_id,
                    name,
                    ..
                } = pointee.as_ref()
                {
                    validate_record_reference(records, declaration_id, name)?;
                } else {
                    require_native_pointer_element(pointee, true, "reference result pointee")?;
                }
                let CppType::Pointer { pointee: source } = address.value_type() else {
                    return Err(
                        "C++ reference binding requires an address, not a scalar value".into(),
                    );
                };
                if let CppType::Record {
                    declaration_id,
                    name,
                    ..
                } = source.as_ref()
                {
                    validate_record_reference(records, declaration_id, name)?;
                } else {
                    require_native_pointer_element(
                        source,
                        true,
                        "reference binding address pointee",
                    )?;
                }
                // Qualification may be added, never removed; widths remain exact.
                if !super::scalar::reference_binds(source, pointee) {
                    return Err(
                        "C++ reference binding changed referent type or removed const".into(),
                    );
                }
                Ok(())
            }
            Self::Dereference {
                pointer,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                pointer.validate(places, records, logical_source)?;
                let CppType::Pointer { pointee } = pointer.value_type() else {
                    return Err("C++ dereference requires a native object pointer".into());
                };
                require_native_pointer_element(pointee, true, "dereference operand")?;
                if !same_scalar_type(&super::scalar::scalar_value_type(pointee), value_type) {
                    return Err("C++ dereference must preserve the native pointee type".into());
                }
                Ok(())
            }
            Self::MemberLoad {
                object,
                field,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                let field_type =
                    validate_member_reference(object, field, places, records, logical_source)?;
                if !same_scalar_type(value_type, field_type) {
                    return Err(format!(
                        "C++ member load of `{}` has a mismatched value type",
                        field.name
                    ));
                }
                Ok(())
            }
            Self::IntegralCast {
                value,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                if matches!(value.value_type(), CppType::Enumeration { .. })
                    || matches!(value_type, CppType::Enumeration { .. })
                {
                    return Err("C++ scoped enum conversion requires an explicit enum cast".into());
                }
                require_integral_scalar(value.value_type(), "integral cast operand")?;
                require_integral_scalar(value_type, "integral cast result")?;
                Ok(())
            }
            Self::EnumCast {
                value,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                if !matches!(value.value_type(), CppType::Enumeration { .. })
                    && !matches!(value_type, CppType::Enumeration { .. })
                {
                    return Err("C++ enum cast must involve a scoped enum".into());
                }
                require_integral_scalar(value.value_type(), "enum cast operand")?;
                require_integral_scalar(value_type, "enum cast result")
            }
            Self::PointerQualification {
                value,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                if !super::scalar::pointer_qualification(value.value_type(), value_type) {
                    return Err("C++ pointer qualification must only add pointee const".into());
                }
                Ok(())
            }
            Self::VoidPointerCast {
                value,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                if !matches!(value.value_type(), CppType::Pointer { pointee }
                    if Scalar::pointer_element(pointee, true).is_some())
                    || !super::scalar::void_pointer(value_type).is_some_and(|is_const| {
                        is_const || !super::scalar::returns_constant_element(value.value_type())
                    })
                {
                    return Err("C++ void pointer conversion requires a native object pointer and preserves pointee const".into());
                }
                Ok(())
            }
            Self::BytePointerCast {
                value,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                value.validate(places, records, logical_source)?;
                if !super::scalar::byte_pointer_cast(value.value_type(), value_type) {
                    return Err("C++ byte pointer cast requires a supported mutable object pointer and the pinned std::byte pointee".into());
                }
                Ok(())
            }
            Self::Binary {
                operator: operator @ (CppBinaryOperator::Add | CppBinaryOperator::Subtract),
                left,
                right,
                value_type: CppType::Pointer { pointee },
                span,
            } => {
                span.validate(logical_source)?;
                require_native_pointer_element(pointee, true, "pointer arithmetic pointee")?;
                left.validate(places, records, logical_source)?;
                right.validate(places, records, logical_source)?;
                let result_type = self.value_type();
                let index = if left.value_type() == result_type {
                    right.value_type()
                } else if *operator == CppBinaryOperator::Add && right.value_type() == result_type {
                    left.value_type()
                } else {
                    return Err("C++ pointer arithmetic requires one matching int pointer".into());
                };
                if *operator == CppBinaryOperator::Subtract
                    && !Scalar::is(index, ScalarKind::Int32, false)
                {
                    return Err("C++ pointer subtraction currently requires an int32 index".into());
                }
                if !Scalar::mutable_kind(index).is_some_and(|kind| {
                    matches!(
                        kind,
                        ScalarKind::Int32
                            | ScalarKind::UInt32
                            | ScalarKind::Int64
                            | ScalarKind::UInt64
                    )
                }) {
                    return Err("C++ pointer arithmetic requires a 32/64-bit integer index".into());
                }
                Ok(())
            }
            Self::Binary {
                operator:
                    operator @ (CppBinaryOperator::Add
                    | CppBinaryOperator::Subtract
                    | CppBinaryOperator::Multiply
                    | CppBinaryOperator::Divide
                    | CppBinaryOperator::Remainder),
                left,
                right,
                value_type,
                span,
                ..
            } => {
                require_scalar_integer(value_type, "binary result type")?;
                if matches!(value_type, CppType::Enumeration { .. }) {
                    return Err(
                        "C++ scoped enum arithmetic requires an explicit integer conversion".into(),
                    );
                }
                let kind = Scalar::mutable_kind(value_type).unwrap();
                if kind.is_wide()
                    && !(matches!(
                        operator,
                        CppBinaryOperator::Divide | CppBinaryOperator::Remainder
                    ) || (*operator == CppBinaryOperator::Multiply
                        && kind == ScalarKind::Int128))
                {
                    return Err(
                        "C++ wide arithmetic supports checked signed multiplication and signed/unsigned division/remainder only".into(),
                    );
                }
                span.validate(logical_source)?;
                left.validate(places, records, logical_source)?;
                right.validate(places, records, logical_source)?;
                if !same_scalar_type(left.value_type(), value_type)
                    || !same_scalar_type(right.value_type(), value_type)
                {
                    return Err("C++ arithmetic requires matching widths and signedness".into());
                }
                Ok(())
            }
            Self::Binary {
                operator:
                    operator @ (CppBinaryOperator::Equal
                    | CppBinaryOperator::NotEqual
                    | CppBinaryOperator::LessThan
                    | CppBinaryOperator::GreaterThan
                    | CppBinaryOperator::LessEqual
                    | CppBinaryOperator::GreaterEqual),
                left,
                right,
                value_type,
                span,
            } => {
                span.validate(logical_source)?;
                require_bool(value_type, false, "comparison result type")?;
                left.validate(places, records, logical_source)?;
                right.validate(places, records, logical_source)?;
                // Record pointers compare for identity only, `p == nullptr`.
                if super::scalar::record_pointee(left.value_type()).is_some()
                    && matches!(
                        operator,
                        CppBinaryOperator::Equal | CppBinaryOperator::NotEqual
                    )
                {
                    if left.value_type() != right.value_type() {
                        return Err("C++ pointer equality requires one record pointer type".into());
                    }
                    return Ok(());
                }
                require_scalar_integer(left.value_type(), "comparison operand")?;
                if !same_scalar_type(left.value_type(), right.value_type()) {
                    return Err("C++ equality requires matching widths and signedness".into());
                }
                Ok(())
            }
            Self::Binary {
                operator: CppBinaryOperator::LogicalAnd,
                left,
                right,
                value_type,
                span,
            } => {
                require_bool(value_type, false, "logical-and result type")?;
                span.validate(logical_source)?;
                left.validate(places, records, logical_source)?;
                right.validate(places, records, logical_source)?;
                require_bool(left.value_type(), false, "logical-and left operand")?;
                require_bool(right.value_type(), false, "logical-and right operand")
            }
        }
    }
}

// Graph validation needs declaration identities throughout the function, not
// lexical visibility. Build this index once per visited function; lexical
// ValidationPlaces separately rejects uses before construction or after scope
// exit. Borrow keys and places so graph edges never copy a declaration's type.
struct FunctionPlaces<'a> {
    function: &'a CppFunction,
    declarations: BTreeMap<&'a str, &'a CppPlace>,
}

impl<'a> FunctionPlaces<'a> {
    fn new(function: &'a CppFunction) -> Result<Self, String> {
        let mut places = Self {
            function,
            declarations: BTreeMap::new(),
        };
        for parameter in &function.parameters {
            places.insert(parameter)?;
        }
        let mut pending = vec![function.body.as_slice()];
        while let Some(body) = pending.pop() {
            for statement in body {
                crate::instrumentation::record_deterministic_work(1);
                match statement {
                    CppStatement::Declare { local, .. } => places.insert(local)?,
                    CppStatement::Scope { body, .. } => pending.push(body),
                    CppStatement::TryCatchInt32 {
                        try_body,
                        binding,
                        handler,
                        ..
                    } => {
                        places.insert(binding)?;
                        pending.push(try_body);
                        pending.push(handler);
                    }
                    CppStatement::If {
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        pending.push(then_branch);
                        pending.push(else_branch);
                    }
                    CppStatement::While { body, .. } => pending.push(body),
                    _ => {}
                }
            }
        }
        Ok(places)
    }

    fn insert(&mut self, place: &'a CppPlace) -> Result<(), String> {
        crate::instrumentation::record_deterministic_work(1);
        if self
            .declarations
            .insert(&place.declaration_id, place)
            .is_some()
        {
            return Err(format!(
                "duplicate C++ place declaration identity `{}` in function `{}`",
                place.declaration_id, self.function.name
            ));
        }
        Ok(())
    }

    fn place_type(&self, declaration_id: &str) -> Option<&'a CppType> {
        crate::instrumentation::record_deterministic_work(1);
        self.declarations
            .get(declaration_id)
            .map(|place| &place.value_type)
    }
}

fn validate_nested_scope(
    body: &[CppStatement],
    cleanups: &[CppCleanup],
    span: &CppSpan,
    outer_places: &ValidationPlaces<'_>,
    records: &RecordIndex<'_>,
    logical_source: &str,
    function_name: &str,
) -> Result<(), String> {
    span.validate(logical_source)?;
    let mut places = outer_places.child();
    let mut local_count = 0;
    for statement in body {
        if let CppStatement::Declare {
            local: candidate,
            initializer,
            span,
        } = statement
        {
            span.validate(logical_source)?;
            candidate.span.validate(logical_source)?;
            if candidate.declaration_id.is_empty() || candidate.name.is_empty() {
                return Err("C++ local is missing declaration identity".into());
            }
            let CppType::Record {
                declaration_id,
                name,
                ..
            } = &candidate.value_type
            else {
                return Err("the nested-scope slice requires destructible record objects".into());
            };
            let record = validate_record_reference(records, declaration_id, name)?;
            record.require_polymorphic_construction_layout(records)?;
            if record.destructor.is_none()
                || !matches!(initializer, CppInitializer::Constructor { .. })
            {
                return Err(format!(
                    "nested C++ local `{}` requires direct construction and nontrivial destruction",
                    candidate.name
                ));
            }
            initializer.validate_for_local(
                &candidate.value_type,
                &places,
                records,
                logical_source,
            )?;
            if places
                .insert(
                    candidate.declaration_id.clone(),
                    (candidate.name.clone(), candidate.value_type.clone()),
                )
                .is_err()
            {
                return Err(format!(
                    "duplicate C++ local declaration identity `{}`",
                    candidate.declaration_id
                ));
            }
            if !places.insert_name(candidate.name.clone()) {
                return Err(format!(
                    "C++ local `{}` shadows another supported place",
                    candidate.name
                ));
            }
            local_count += 1;
        } else {
            statement.validate(&places, records, logical_source)?;
        }
    }
    if local_count == 0 {
        return Err(format!(
            "nested scope in `{function_name}` must declare at least one destructible object"
        ));
    }
    for cleanup in cleanups {
        cleanup.validate(&places, records, logical_source)?;
    }
    Ok(())
}

fn sequence_always_returns(statements: &[CppStatement]) -> bool {
    statements.iter().any(CppStatement::always_returns)
}

fn sequence_contains_return(statements: &[CppStatement]) -> bool {
    statements.iter().any(|statement| match statement {
        CppStatement::ReturnConstruct { .. }
        | CppStatement::ReturnAggregateCall { .. }
        | CppStatement::ReturnRecord { .. }
        | CppStatement::Return { .. }
        | CppStatement::ReturnVoid { .. }
        | CppStatement::ReturnCall { .. } => true,
        CppStatement::If {
            then_branch,
            else_branch,
            ..
        } => sequence_contains_return(then_branch) || sequence_contains_return(else_branch),
        CppStatement::Scope { body, .. } | CppStatement::While { body, .. } => {
            sequence_contains_return(body)
        }
        CppStatement::TryCatchInt32 {
            try_body, handler, ..
        } => sequence_contains_return(try_body) || sequence_contains_return(handler),
        _ => false,
    })
}

/// A `while` body is a scope of its own: its locals are scalars and
/// pointers, declared for one iteration, and need no destruction.
fn validate_loop_body(
    body: &[CppStatement],
    places: &ValidationPlaces<'_>,
    records: &RecordIndex<'_>,
    logical_source: &str,
    allow_scalar_handler: bool,
) -> Result<(), String> {
    let mut scope = places.child();
    for statement in body {
        crate::instrumentation::record_deterministic_work(1);
        if allow_scalar_handler
            && let CppStatement::TryCatchInt32 {
                try_body,
                binding,
                handler,
                span,
            } = statement
        {
            span.validate(logical_source)?;
            binding.span.validate(logical_source)?;
            if binding.declaration_id.is_empty() || binding.name.is_empty() {
                return Err("C++ catch binding is missing declaration identity".into());
            }
            require_int32(&binding.value_type, false, "catch binding")?;
            if scope.contains_key(&binding.declaration_id) || scope.contains_name(&binding.name) {
                return Err(format!(
                    "C++ catch binding `{}` shadows another supported place",
                    binding.name
                ));
            }
            for statement in try_body {
                statement.validate(&scope, records, logical_source)?;
            }
            let mut handler_scope = scope.child();
            handler_scope.insert_name(binding.name.clone());
            handler_scope
                .insert(
                    binding.declaration_id.clone(),
                    (binding.name.clone(), binding.value_type.clone()),
                )
                .map_err(|()| "duplicate C++ catch binding identity")?;
            for statement in handler {
                statement.validate(&handler_scope, records, logical_source)?;
            }
            continue;
        }
        let CppStatement::Declare {
            local,
            initializer,
            span,
        } = statement
        else {
            statement.validate(&scope, records, logical_source)?;
            continue;
        };
        span.validate(logical_source)?;
        local.span.validate(logical_source)?;
        if local.declaration_id.is_empty() || local.name.is_empty() {
            return Err("C++ local is missing declaration identity".into());
        }
        match &local.value_type {
            CppType::Integer { .. } | CppType::Enumeration { .. } => require_scalar_integer(
                &super::scalar::scalar_value_type(&local.value_type),
                "loop-body local",
            )?,
            CppType::Pointer { .. } => {
                require_object_pointer_value(&local.value_type, "loop-body pointer local")?
            }
            CppType::Parameter { .. } => {}
            _ => return Err("a C++ loop body declares only scalar and pointer locals".into()),
        }
        initializer.validate_for_local(&local.value_type, &scope, records, logical_source)?;
        if scope
            .insert(
                local.declaration_id.clone(),
                (local.name.clone(), local.value_type.clone()),
            )
            .is_err()
        {
            return Err(format!(
                "duplicate C++ local declaration identity `{}`",
                local.declaration_id
            ));
        }
        if !scope.insert_name(local.name.clone()) {
            return Err(format!(
                "C++ local `{}` shadows another supported place",
                local.name
            ));
        }
    }
    Ok(())
}

fn sequence_contains_throw(statements: &[CppStatement]) -> bool {
    statements.iter().any(|statement| match statement {
        CppStatement::Throw { .. }
        | CppStatement::ThrowIosFailure { .. }
        | CppStatement::ThrowAggregate { .. } => true,
        CppStatement::If {
            then_branch,
            else_branch,
            ..
        } => sequence_contains_throw(then_branch) || sequence_contains_throw(else_branch),
        CppStatement::Scope { body, .. } | CppStatement::While { body, .. } => {
            sequence_contains_throw(body)
        }
        CppStatement::TryCatchInt32 {
            try_body, handler, ..
        } => sequence_contains_throw(try_body) || sequence_contains_throw(handler),
        _ => false,
    })
}

impl CppStatement {
    fn always_returns(&self) -> bool {
        match self {
            Self::ReturnConstruct { .. }
            | Self::ReturnAggregateCall { .. }
            | Self::ReturnRecord { .. }
            | Self::Return { .. }
            | Self::ReturnVoid { .. }
            | Self::ReturnCall { .. }
            | Self::Throw { .. }
            | Self::ThrowIosFailure { .. }
            | Self::ThrowAggregate { .. }
            | Self::Unreachable { .. } => true,
            Self::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => match condition.constant_boolean() {
                Some(true) => sequence_always_returns(then_branch),
                Some(false) => sequence_always_returns(else_branch),
                None => {
                    sequence_always_returns(then_branch) && sequence_always_returns(else_branch)
                }
            },
            Self::Scope { body, .. } => sequence_always_returns(body),
            // The body may run no iteration.
            Self::While { .. } => false,
            Self::TryCatchInt32 {
                try_body, handler, ..
            } => sequence_always_returns(try_body) && sequence_always_returns(handler),
            Self::Declare { .. }
            | Self::Assign { .. }
            | Self::NewObject { .. }
            | Self::DeleteObject { .. }
            | Self::Store { .. }
            | Self::CallStore { .. }
            | Self::MemberStore { .. }
            | Self::MemberConstruct { .. }
            | Self::BaseConstruct { .. }
            | Self::BaseDestruct { .. }
            | Self::TrivialCopy { .. }
            | Self::AssignConstructionCall { .. }
            | Self::Assume { .. }
            | Self::LibraryAssert { .. }
            | Self::Call { .. } => false,
        }
    }
}

fn validate_reachable_calls(
    declaration_id: &str,
    functions: &BTreeMap<String, &CppFunction>,
    records: &RecordIndex<'_>,
    exception_behavior: CppExceptionBehavior,
    visiting: &mut Vec<String>,
    visited: &mut BTreeMap<String, (usize, bool)>,
) -> Result<(usize, bool), String> {
    crate::instrumentation::record_deterministic_work(1);
    if let Some(depth) = visited.get(declaration_id) {
        return Ok(*depth);
    }
    if let Some(start) = visiting.iter().position(|active| active == declaration_id) {
        let mut cycle = visiting[start..]
            .iter()
            .filter_map(|identity| {
                functions
                    .get(identity)
                    .map(|function| function.name.as_str())
            })
            .collect::<Vec<_>>();
        cycle.push(
            functions
                .get(declaration_id)
                .map_or("<unknown>", |function| function.name.as_str()),
        );
        return Err(format!(
            "recursive C++ calls are outside the supported slice: {}",
            cycle.join(" -> ")
        ));
    }
    super::budget::limit(
        "call graph depth",
        visiting.len() + 1,
        super::budget::MAX_CALL_DEPTH,
    )?;
    let function = functions.get(declaration_id).ok_or_else(|| {
        format!("C++ reachable graph refers to missing declaration `{declaration_id}`")
    })?;
    visiting.push(declaration_id.to_string());
    let places = FunctionPlaces::new(function)?;
    let mut addresses = Vec::new();
    collect_local_function_addresses(&function.body, &mut addresses);
    for address in addresses {
        validate_function_address(
            address,
            functions,
            records,
            exception_behavior,
            visiting,
            visited,
        )?;
    }
    let mut calls = Vec::new();
    collect_calls(&function.body, &mut calls);
    let mut depth = 1usize;
    let mut observes_constant_context = false;
    for call in calls {
        if let CollectedCall::ConstantEvaluationObservation {
            scalar_initialization,
        } = &call
        {
            if *scalar_initialization {
                return Err(
                    "read-only scalar initialization cannot observe constant-evaluation context"
                        .into(),
                );
            }
            observes_constant_context = true;
            continue;
        }
        let scalar_initialization = matches!(
            &call,
            CollectedCall::Ordinary {
                scalar_initialization: true,
                ..
            }
        );
        crate::instrumentation::record_deterministic_work(1);
        let (callee, arguments) = match &call {
            CollectedCall::Ordinary {
                callee, arguments, ..
            }
            | CollectedCall::Constructor {
                callee, arguments, ..
            }
            | CollectedCall::ReturnedConstructor {
                callee, arguments, ..
            }
            | CollectedCall::MemberConstructor {
                callee, arguments, ..
            }
            | CollectedCall::BaseConstructor {
                callee, arguments, ..
            } => (*callee, *arguments),
            CollectedCall::Destructor { callee, .. }
            | CollectedCall::BaseDestructor { callee, .. } => (*callee, &[][..]),
            CollectedCall::ConstantEvaluationObservation { .. } => {
                unreachable!("observation handled above")
            }
        };
        callee.span.validate(&function.span.file)?;
        for address in function_addresses(arguments) {
            validate_function_address(
                address,
                functions,
                records,
                exception_behavior,
                visiting,
                visited,
            )?;
        }
        if callee.through_pointer {
            validate_pointer_call(&places, function, &call, records)?;
            continue;
        }
        let target = functions.get(&callee.declaration_id).ok_or_else(|| {
            format!(
                "C++ call to `{}` refers to missing reachable definition `{}`",
                callee.name, callee.declaration_id
            )
        })?;
        if target.name != callee.name {
            return Err(format!(
                "C++ declaration `{}` is named `{}`, not `{}`",
                callee.declaration_id, target.name, callee.name
            ));
        }
        match call {
            CollectedCall::Ordinary {
                destination,
                observer,
                ..
            } => {
                if arguments.iter().any(CppCallArgument::is_record_temporary) {
                    // These arguments have already passed trivial-record validation.
                    // The opaque ios_failure profile propagates out of the frame,
                    // where callable completion retires its automatic storage.
                    if !target.declared_noexcept
                        && exception_behavior != CppExceptionBehavior::IosFailure
                    {
                        return Err(
                            "C++ record temporary calls require a nonthrowing callee or the ios_failure propagation profile".into()
                        );
                    }
                    if arguments
                        .iter()
                        .any(|argument| matches!(argument, CppCallArgument::Reference { .. }))
                        && !matches!(target.function_kind, CppFunctionKind::Method { .. })
                    {
                        return Err("C++ record temporary calls permit only a direct method receiver reference".into());
                    }
                }
                if observer && !target.declared_noexcept {
                    return Err("C++ expression observers require nonthrowing callees".into());
                }
                if destination.is_some_and(|value| {
                    value != &target.return_type
                        && !same_scalar_type(
                            &super::scalar::scalar_value_type(value),
                            &target.return_type,
                        )
                }) {
                    return Err("C++ call result does not match its capture or return type".into());
                }
                if !matches!(
                    target.function_kind,
                    CppFunctionKind::Free
                        | CppFunctionKind::StaticMethod { .. }
                        | CppFunctionKind::Method { .. }
                ) {
                    return Err(format!(
                        "ordinary C++ call from `{}` cannot invoke object operation `{}`",
                        function.name, target.name
                    ));
                }
                validate_call_arguments(
                    &places,
                    target.name.as_str(),
                    &target.parameters,
                    arguments,
                    records,
                )?;
            }
            CollectedCall::Constructor { local, .. } => {
                let CppFunctionKind::Constructor {
                    record_declaration_id,
                    record_name,
                } = &target.function_kind
                else {
                    return Err(format!(
                        "C++ local `{}` construction refers to non-constructor `{}`",
                        local.name, target.name
                    ));
                };
                if !matches!(
                    &local.value_type,
                    CppType::Record { declaration_id, name, .. }
                        if declaration_id == record_declaration_id && name == record_name
                ) {
                    return Err(format!(
                        "C++ constructor `{}` does not construct local `{}`",
                        target.name, local.name
                    ));
                }
                let Some((_, explicit_parameters)) = target.parameters.split_first() else {
                    return Err(format!(
                        "C++ constructor `{}` is missing its object parameter",
                        target.name
                    ));
                };
                validate_call_arguments(
                    &places,
                    target.name.as_str(),
                    explicit_parameters,
                    arguments,
                    records,
                )?;
            }
            CollectedCall::ReturnedConstructor {
                value_type,
                opaque_copy,
                ..
            } => {
                if opaque_copy && (target.axiom.is_none() || !target.has_nonthrowing_interface()) {
                    return Err("C++ opaque copy construction requires a nonthrowing opaque constructor interface".into());
                }
                let CppFunctionKind::Constructor {
                    record_declaration_id,
                    record_name,
                } = &target.function_kind
                else {
                    return Err("C++ returned construction refers to a non-constructor".into());
                };
                if !matches!(value_type, CppType::Record { declaration_id, name, is_const: false }
                    if declaration_id == record_declaration_id && name == record_name)
                {
                    return Err(
                        "C++ returned constructor does not match its nominal result type".into(),
                    );
                }
                let Some((_, explicit_parameters)) = target.parameters.split_first() else {
                    return Err("C++ returned constructor is missing its object parameter".into());
                };
                if opaque_copy
                    && !matches!(explicit_parameters, [CppPlace {
                        value_type: CppType::LvalueReference { pointee }, ..
                    }] if matches!(pointee.as_ref(), CppType::Record { declaration_id, name, .. }
                        if declaration_id == record_declaration_id && name == record_name))
                {
                    return Err(
                        "C++ opaque copy constructor must take a reference to its own record type"
                            .into(),
                    );
                }
                validate_call_arguments(
                    &places,
                    &target.name,
                    explicit_parameters,
                    arguments,
                    records,
                )?;
            }
            CollectedCall::MemberConstructor { object, field, .. } => {
                let CppFunctionKind::Constructor {
                    record_declaration_id,
                    record_name,
                } = &target.function_kind
                else {
                    return Err("C++ embedded construction refers to a non-constructor".into());
                };
                let root = places
                    .place_type(&object.declaration_id)
                    .ok_or("unknown embedded-construction object")?;
                let (field_type, _) = records.resolve_path(
                    root,
                    object
                        .projections
                        .iter()
                        .map(CppProjection::as_ref)
                        .chain(std::iter::once(ProjectionRef::Field(field))),
                )?;
                if !matches!(field_type, CppType::Record { declaration_id, name, is_const: false }
                    if declaration_id == record_declaration_id && name == record_name)
                {
                    return Err(
                        "C++ embedded constructor does not match its nominal field type".into(),
                    );
                }
                let Some((_, explicit_parameters)) = target.parameters.split_first() else {
                    return Err("C++ embedded constructor is missing its object parameter".into());
                };
                validate_call_arguments(
                    &places,
                    target.name.as_str(),
                    explicit_parameters,
                    arguments,
                    records,
                )?;
            }
            CollectedCall::BaseConstructor { base, .. } => {
                if !matches!(&target.function_kind, CppFunctionKind::Constructor {
                    record_declaration_id, record_name,
                } if *record_declaration_id == base.base_declaration_id
                    && *record_name == base.base_name)
                {
                    return Err("C++ base construction does not call its base's constructor".into());
                }
                let Some((_, explicit_parameters)) = target.parameters.split_first() else {
                    return Err("C++ base constructor is missing its object parameter".into());
                };
                validate_call_arguments(
                    &places,
                    target.name.as_str(),
                    explicit_parameters,
                    arguments,
                    records,
                )?;
            }
            CollectedCall::BaseDestructor { base, .. } => {
                if !matches!(&target.function_kind, CppFunctionKind::Destructor {
                    record_declaration_id, record_name,
                } if *record_declaration_id == base.base_declaration_id
                    && *record_name == base.base_name)
                {
                    return Err("C++ base destruction does not call its base's destructor".into());
                }
            }
            CollectedCall::Destructor { object, .. } => {
                let CppFunctionKind::Destructor {
                    record_declaration_id,
                    record_name,
                } = &target.function_kind
                else {
                    return Err(format!(
                        "C++ cleanup for `{}` refers to non-destructor `{}`",
                        object.name, target.name
                    ));
                };
                if !matches!(
                    places.place_type(&object.declaration_id),
                    Some(CppType::Record { declaration_id, name, .. })
                        if declaration_id == record_declaration_id && name == record_name
                ) {
                    return Err(format!(
                        "C++ destructor `{}` does not destroy object `{}`",
                        target.name, object.name
                    ));
                }
                if target.parameters.len() != 1 {
                    return Err(format!(
                        "C++ destructor `{}` has an invalid object interface",
                        target.name
                    ));
                }
            }
            CollectedCall::ConstantEvaluationObservation { .. } => {
                unreachable!("observation handled above")
            }
        }
        let (child_depth, child_observes_constant_context) = validate_reachable_calls(
            &callee.declaration_id,
            functions,
            records,
            exception_behavior,
            visiting,
            visited,
        )?;
        if scalar_initialization && child_observes_constant_context {
            return Err(
                "read-only scalar initialization requires context-independent callees".into(),
            );
        }
        observes_constant_context |= child_observes_constant_context;
        // Cached subgraphs still contribute their full depth to this path.
        depth = depth.max(child_depth + 1);
        super::budget::limit("call graph depth", depth, super::budget::MAX_CALL_DEPTH)?;
    }
    // A call to a virtual method may run any method that overrides it, so
    // those are reached from it: a call back through the interface is
    // recursion like any other.
    for overrider in function
        .virtual_method
        .iter()
        .flat_map(|method| &method.overridden_by)
    {
        crate::instrumentation::record_deterministic_work(1);
        let (child_depth, child_observes_constant_context) = validate_reachable_calls(
            &overrider.declaration_id,
            functions,
            records,
            exception_behavior,
            visiting,
            visited,
        )?;
        observes_constant_context |= child_observes_constant_context;
        depth = depth.max(child_depth);
    }
    visiting.pop();
    let summary = (depth, observes_constant_context);
    visited.insert(declaration_id.to_string(), summary);
    Ok(summary)
}

enum CollectedCall<'a> {
    ConstantEvaluationObservation {
        scalar_initialization: bool,
    },
    Ordinary {
        callee: &'a CppFunctionReference,
        arguments: &'a [CppCallArgument],
        destination: Option<&'a CppType>,
        observer: bool,
        scalar_initialization: bool,
        /// A statement call, a local's initializing call, or a returned
        /// call: the positions a call through a function pointer may take.
        pointer_admitted: bool,
    },
    Constructor {
        local: &'a CppPlace,
        callee: &'a CppFunctionReference,
        arguments: &'a [CppCallArgument],
    },
    ReturnedConstructor {
        value_type: &'a CppType,
        callee: &'a CppFunctionReference,
        arguments: &'a [CppCallArgument],
        opaque_copy: bool,
    },
    MemberConstructor {
        object: &'a CppPlaceReference,
        field: &'a CppFieldReference,
        callee: &'a CppFunctionReference,
        arguments: &'a [CppCallArgument],
    },
    BaseConstructor {
        base: &'a CppBaseReference,
        callee: &'a CppFunctionReference,
        arguments: &'a [CppCallArgument],
    },
    BaseDestructor {
        base: &'a CppBaseReference,
        callee: &'a CppFunctionReference,
    },
    Destructor {
        object: &'a CppPlaceReference,
        callee: &'a CppFunctionReference,
    },
}

/// The `&f` values that initialize function-pointer locals.
fn collect_local_function_addresses<'a>(
    statements: &'a [CppStatement],
    addresses: &mut Vec<&'a CppExpression>,
) {
    for statement in statements {
        match statement {
            CppStatement::Declare {
                initializer:
                    CppInitializer::Value {
                        value: value @ CppExpression::FunctionAddress { .. },
                    },
                ..
            } => addresses.push(value),
            CppStatement::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_local_function_addresses(then_branch, addresses);
                collect_local_function_addresses(else_branch, addresses);
            }
            CppStatement::Scope { body, .. } | CppStatement::While { body, .. } => {
                collect_local_function_addresses(body, addresses)
            }
            CppStatement::TryCatchInt32 {
                try_body, handler, ..
            } => {
                collect_local_function_addresses(try_body, addresses);
                collect_local_function_addresses(handler, addresses);
            }
            _ => {}
        }
    }
}

fn collect_calls<'a>(statements: &'a [CppStatement], calls: &mut Vec<CollectedCall<'a>>) {
    collect_calls_in(statements, calls, &mut collect_calls);
}

fn collect_calls_in<'a>(
    statements: &'a [CppStatement],
    calls: &mut Vec<CollectedCall<'a>>,
    children: &mut impl FnMut(&'a [CppStatement], &mut Vec<CollectedCall<'a>>),
) {
    for statement in statements {
        let first = calls.len();
        collect_statement_expression_calls(statement, calls);
        match statement {
            CppStatement::ReturnConstruct {
                callee,
                arguments,
                value_type,
                ..
            } => {
                calls.push(CollectedCall::ReturnedConstructor {
                    value_type,
                    opaque_copy: false,
                    callee,
                    arguments,
                });
                collect_nested_calls(arguments, calls);
            }
            CppStatement::ReturnAggregateCall {
                callee,
                arguments,
                value_type,
                ..
            }
            | CppStatement::AssignConstructionCall {
                callee,
                arguments,
                value_type,
                ..
            } => {
                collect_scalar_call(callee, arguments, Some(value_type), calls);
            }
            CppStatement::MemberConstruct {
                object,
                field,
                callee,
                arguments,
                ..
            } => {
                calls.push(CollectedCall::MemberConstructor {
                    object,
                    field,
                    callee,
                    arguments,
                });
                collect_nested_calls(arguments, calls);
            }
            CppStatement::BaseConstruct {
                base,
                callee,
                arguments,
                ..
            } => {
                calls.push(CollectedCall::BaseConstructor {
                    base,
                    callee,
                    arguments,
                });
                collect_nested_calls(arguments, calls);
            }
            CppStatement::BaseDestruct { base, callee, .. } => {
                calls.push(CollectedCall::BaseDestructor { base, callee });
            }
            CppStatement::Declare {
                local,
                initializer:
                    CppInitializer::ConstructionCall {
                        callee, arguments, ..
                    },
                ..
            } => {
                collect_scalar_call(callee, arguments, Some(&local.value_type), calls);
            }
            CppStatement::Declare {
                local,
                initializer:
                    CppInitializer::Call {
                        callee,
                        arguments,
                        conversions,
                        ..
                    },
                ..
            } => collect_ordinary_call(
                callee,
                arguments,
                Some(
                    conversions
                        .first()
                        .map_or(&local.value_type, |cast| &cast.source_type),
                ),
                true,
                calls,
            ),
            CppStatement::Declare {
                local,
                initializer:
                    CppInitializer::Constructor {
                        callee, arguments, ..
                    },
                ..
            } => calls.push(CollectedCall::Constructor {
                local,
                callee,
                arguments,
            }),
            CppStatement::Declare { .. } => {}
            CppStatement::Call {
                callee, arguments, ..
            } => collect_ordinary_call(callee, arguments, None, true, calls),
            CppStatement::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                if let CppCondition::Call { call } = condition {
                    collect_scalar_call(
                        &call.callee,
                        &call.arguments,
                        Some(&call.value_type),
                        calls,
                    );
                }
                children(then_branch, calls);
                children(else_branch, calls);
            }
            CppStatement::While { body, .. } => children(body, calls),
            CppStatement::Scope { body, cleanups, .. } => {
                children(body, calls);
                for cleanup in cleanups {
                    let CppCleanup::Destructor { object, callee, .. } = cleanup;
                    calls.push(CollectedCall::Destructor { object, callee });
                }
            }
            CppStatement::TryCatchInt32 {
                try_body, handler, ..
            } => {
                children(try_body, calls);
                children(handler, calls);
            }
            CppStatement::ReturnCall {
                callee,
                arguments,
                value_type,
                conversions,
                cleanups,
                ..
            } => {
                collect_ordinary_call(
                    callee,
                    arguments,
                    Some(
                        conversions
                            .first()
                            .map_or(value_type, |cast| &cast.source_type),
                    ),
                    true,
                    calls,
                );
                for cleanup in cleanups {
                    let CppCleanup::Destructor { object, callee, .. } = cleanup;
                    calls.push(CollectedCall::Destructor { object, callee });
                }
            }
            CppStatement::ReturnRecord { cleanups, .. }
            | CppStatement::Return { cleanups, .. }
            | CppStatement::ReturnVoid { cleanups, .. } => {
                for cleanup in cleanups {
                    let CppCleanup::Destructor { object, callee, .. } = cleanup;
                    calls.push(CollectedCall::Destructor { object, callee });
                }
            }
            CppStatement::Unreachable { .. }
            | CppStatement::Throw { .. }
            | CppStatement::ThrowIosFailure { .. }
            | CppStatement::ThrowAggregate { .. }
            | CppStatement::Assume { .. }
            | CppStatement::LibraryAssert { .. }
            | CppStatement::Assign { .. }
            | CppStatement::NewObject { .. }
            | CppStatement::DeleteObject { .. }
            | CppStatement::Store { .. }
            | CppStatement::MemberStore { .. }
            | CppStatement::TrivialCopy { .. } => {}
            CppStatement::CallStore {
                callee,
                arguments,
                value_type,
                ..
            } => collect_scalar_call(callee, arguments, Some(value_type), calls),
        }
        if matches!(statement, CppStatement::Declare { local, .. }
            if Scalar::of(&local.value_type).is_some_and(|scalar| scalar.is_const))
        {
            for call in &mut calls[first..] {
                match call {
                    CollectedCall::Ordinary {
                        scalar_initialization,
                        ..
                    }
                    | CollectedCall::ConstantEvaluationObservation {
                        scalar_initialization,
                    } => *scalar_initialization = true,
                    _ => {}
                }
            }
        }
    }
}

fn collect_statement_expression_calls<'a>(
    statement: &'a CppStatement,
    calls: &mut Vec<CollectedCall<'a>>,
) {
    match statement {
        CppStatement::Return { value, .. }
        | CppStatement::Throw { value, .. }
        | CppStatement::Assign { value, .. }
        | CppStatement::MemberStore { value, .. }
        | CppStatement::Declare {
            initializer: CppInitializer::Value { value },
            ..
        }
        | CppStatement::Assume {
            condition: value, ..
        }
        | CppStatement::LibraryAssert {
            condition: value, ..
        } => collect_expression_calls(value, calls),
        CppStatement::Store { pointer, value, .. } => {
            collect_expression_calls(pointer, calls);
            collect_expression_calls(value, calls);
        }
        CppStatement::NewObject { fields, .. } | CppStatement::ThrowAggregate { fields, .. } => {
            for field in fields {
                collect_expression_calls(&field.value, calls);
            }
        }
        CppStatement::DeleteObject { pointer, .. } => collect_expression_calls(pointer, calls),
        CppStatement::CallStore { value, .. } => collect_expression_calls(value, calls),
        CppStatement::If {
            condition: CppCondition::Expression(value),
            ..
        } => collect_expression_calls(value, calls),
        CppStatement::While { condition, .. } => collect_expression_calls(condition, calls),
        CppStatement::Declare {
            initializer: CppInitializer::Aggregate { fields, .. },
            ..
        } => {
            for field in fields {
                collect_expression_calls(&field.value, calls);
            }
        }
        _ => {}
    }
}

fn collect_expression_calls<'a>(value: &'a CppExpression, calls: &mut Vec<CollectedCall<'a>>) {
    crate::instrumentation::record_deterministic_work(1);
    match value {
        CppExpression::RuntimeConstantEvaluation { .. } => {
            calls.push(CollectedCall::ConstantEvaluationObservation {
                scalar_initialization: false,
            })
        }
        CppExpression::ObserverCall {
            callee,
            arguments,
            value_type,
            returned_member,
            reference_load,
            ..
        } => {
            calls.push(CollectedCall::Ordinary {
                callee,
                arguments,
                destination: Some(
                    returned_member
                        .as_ref()
                        .map_or(reference_load.as_deref().unwrap_or(value_type), |member| {
                            &member.reference_type
                        }),
                ),
                observer: true,
                scalar_initialization: false,
                pointer_admitted: false,
            });
            let first = calls.len();
            collect_nested_calls(arguments, calls);
            for call in &mut calls[first..] {
                if let CollectedCall::Ordinary { observer, .. } = call {
                    *observer = true;
                }
            }
        }
        CppExpression::ReferenceBinding { address: value, .. }
        | CppExpression::Dereference { pointer: value, .. }
        | CppExpression::LogicalNot { value, .. }
        | CppExpression::IntegralCast { value, .. }
        | CppExpression::EnumCast { value, .. }
        | CppExpression::PointerQualification { value, .. }
        | CppExpression::VoidPointerCast { value, .. }
        | CppExpression::BytePointerCast { value, .. } => collect_expression_calls(value, calls),
        CppExpression::Binary { left, right, .. } => {
            collect_expression_calls(left, calls);
            collect_expression_calls(right, calls);
        }
        _ => {}
    }
}

pub(super) fn observer_callees(import: &super::PreparedCppImport) -> BTreeSet<String> {
    let mut result = BTreeSet::new();
    for function in import
        .export()
        .functions
        .iter()
        .chain(&import.export().reachable_functions)
    {
        let mut calls = Vec::new();
        collect_calls(&function.body, &mut calls);
        for call in calls {
            if let CollectedCall::Ordinary {
                callee,
                observer: true,
                ..
            } = call
            {
                result.insert(callee.declaration_id.clone());
            }
        }
    }
    result
}

fn collect_scalar_call<'a>(
    callee: &'a CppFunctionReference,
    arguments: &'a [CppCallArgument],
    destination: Option<&'a CppType>,
    calls: &mut Vec<CollectedCall<'a>>,
) {
    collect_ordinary_call(callee, arguments, destination, false, calls);
}

fn collect_ordinary_call<'a>(
    callee: &'a CppFunctionReference,
    arguments: &'a [CppCallArgument],
    destination: Option<&'a CppType>,
    pointer_admitted: bool,
    calls: &mut Vec<CollectedCall<'a>>,
) {
    calls.push(CollectedCall::Ordinary {
        callee,
        arguments,
        destination,
        observer: false,
        scalar_initialization: false,
        pointer_admitted,
    });
    collect_nested_calls(arguments, calls);
}

fn collect_nested_calls<'a>(arguments: &'a [CppCallArgument], calls: &mut Vec<CollectedCall<'a>>) {
    for argument in arguments {
        if let CppCallArgument::Construct {
            callee,
            arguments,
            value_type,
            opaque_copy,
            ..
        } = argument
        {
            calls.push(CollectedCall::ReturnedConstructor {
                callee,
                arguments,
                value_type,
                opaque_copy: *opaque_copy,
            });
            collect_nested_calls(arguments, calls);
        }
        if let CppCallArgument::Value { value } = argument {
            collect_expression_calls(value, calls);
        }
        if let CppCallArgument::Call {
            callee,
            arguments,
            value_type,
            ..
        } = argument
        {
            calls.push(CollectedCall::Ordinary {
                callee,
                arguments,
                destination: Some(value_type),
                observer: false,
                scalar_initialization: false,
                pointer_admitted: false,
            });
            collect_nested_calls(arguments, calls);
        }
    }
}

fn validate_call_arguments(
    caller: &FunctionPlaces<'_>,
    callee_name: &str,
    parameters: &[CppPlace],
    arguments: &[CppCallArgument],
    records: &RecordIndex<'_>,
) -> Result<(), String> {
    let parameters = parameters
        .iter()
        .map(|parameter| (parameter.name.as_str(), &parameter.value_type))
        .collect::<Vec<_>>();
    validate_argument_types(caller, callee_name, &parameters, arguments, records)
}

/// The arguments of a call against its callee's parameter names and types.
fn validate_argument_types(
    caller: &FunctionPlaces<'_>,
    callee_name: &str,
    parameters: &[(&str, &CppType)],
    arguments: &[CppCallArgument],
    records: &RecordIndex<'_>,
) -> Result<(), String> {
    if arguments.len() != parameters.len() {
        return Err(format!(
            "C++ call from `{}` to `{}` has {} arguments for {} parameters",
            caller.function.name,
            callee_name,
            arguments.len(),
            parameters.len()
        ));
    }
    for (index, (argument, &(parameter_name, parameter_type))) in
        arguments.iter().zip(parameters).enumerate()
    {
        let compatible = match (argument, parameter_type) {
            (CppCallArgument::RecordCopy { value_type, .. }, CppType::Record { .. }) => {
                value_type == parameter_type
            }
            (
                CppCallArgument::Call { value_type, .. }
                | CppCallArgument::Construct { value_type, .. },
                expected,
            ) => {
                same_scalar_type(value_type, expected)
                    || matches!((value_type, expected), (CppType::Record { .. }, CppType::Record { .. }) if value_type == expected)
            }
            (
                CppCallArgument::Value { value },
                CppType::Boolean {
                    bits: 8,
                    is_const: false,
                },
            ) => matches!(
                value.value_type(),
                CppType::Boolean {
                    bits: 8,
                    is_const: false,
                }
            ),
            (
                CppCallArgument::Value { value },
                CppType::Integer { .. } | CppType::Enumeration { .. },
            ) => same_scalar_type(value.value_type(), parameter_type),
            // A value of an abstract type argument, passed to a generic
            // body's method at the same argument.
            (CppCallArgument::Value { value }, CppType::Parameter { name, .. }) => matches!(
                value.value_type(),
                CppType::Parameter { name: actual, .. } if actual == name
            ),
            (
                CppCallArgument::Reference { place },
                CppType::LvalueReference { pointee: expected },
            ) => {
                if let Some(root) = caller.place_type(&place.declaration_id) {
                    let (actual, actual_const) = resolve_reference_type(root, place, records)?;
                    match (actual, expected.as_ref()) {
                        (actual, expected)
                            if Scalar::pointer_element(expected, true).is_some()
                                && same_scalar_type(
                                    &super::scalar::scalar_value_type(actual),
                                    &super::scalar::scalar_value_type(expected),
                                ) =>
                        {
                            let expected_const =
                                Scalar::of(expected).is_some_and(|scalar| scalar.is_const);
                            (!place.projections.is_empty()
                                || matches!(
                                    root,
                                    CppType::LvalueReference { .. } | CppType::Integer { .. }
                                ))
                                && (expected_const || !actual_const)
                        }
                        (
                            CppType::Record {
                                declaration_id: actual_id,
                                name: actual_name,
                                ..
                            },
                            CppType::Record {
                                declaration_id,
                                name,
                                is_const,
                            },
                        ) => {
                            actual_id == declaration_id
                                && actual_name == name
                                && (*is_const || !actual_const)
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
            (
                CppCallArgument::Value {
                    value:
                        value @ (CppExpression::FunctionAddress { .. }
                        | CppExpression::ClosureInstance { .. }),
                },
                pointer,
            ) if pointer.is_function_pointer() => {
                same_function_pointer_type(value.value_type(), parameter_type)
            }
            // A function-pointer parameter or local passed on as it is.
            (
                CppCallArgument::Value {
                    value:
                        CppExpression::Load {
                            place, value_type, ..
                        },
                },
                pointer,
            ) if pointer.is_function_pointer() => {
                place.projections.is_empty()
                    && caller
                        .place_type(&place.declaration_id)
                        .is_some_and(|root| same_function_pointer_type(root, parameter_type))
                    && same_function_pointer_type(value_type, parameter_type)
            }
            (CppCallArgument::Value { value }, CppType::Pointer { .. }) => {
                require_object_pointer_value(parameter_type, "call pointer parameter").is_ok()
                    && require_object_pointer_value(value.value_type(), "call pointer argument")
                        .is_ok()
                    && same_scalar_type(parameter_type, value.value_type())
            }
            _ => false,
        };
        if !compatible {
            let parameter = if parameter_name.is_empty() {
                String::new()
            } else {
                format!(" for parameter `{parameter_name}`")
            };
            return Err(format!(
                "C++ call from `{}` to `{}` has unsupported argument {}{parameter}",
                caller.function.name,
                callee_name,
                index + 1,
            ));
        }
    }
    Ok(())
}

struct CheckedConstants<'a> {
    declarations: BTreeMap<String, &'a CppConstant>,
    dependencies: BTreeMap<String, Option<String>>,
}

// Structural dependency order and compiler evaluation agreement are checked
// independently of the inventory budget. Each initializer uses checked prior
// values, rather than recursively expanding the dependency chain.
fn validate_constant_inventory<'a>(
    inventory: &'a [CppConstant],
    logical_source: &str,
    alias_sources: &BTreeSet<String>,
) -> Result<CheckedConstants<'a>, String> {
    let mut constants = BTreeMap::new();
    let mut dependencies = BTreeMap::new();
    for constant in inventory {
        crate::instrumentation::record_deterministic_work(1);
        let dependency = constant.validate(logical_source, alias_sources, &constants)?;
        if constants
            .insert(constant.declaration_id.clone(), constant)
            .is_some()
        {
            return Err(format!(
                "duplicate C++ constant declaration identity `{}`",
                constant.declaration_id
            ));
        }
        dependencies.insert(constant.declaration_id.clone(), dependency);
    }

    Ok(CheckedConstants {
        declarations: constants,
        dependencies,
    })
}

impl CppConstant {
    fn validate(
        &self,
        _logical_source: &str,
        alias_sources: &BTreeSet<String>,
        prior_constants: &BTreeMap<String, &CppConstant>,
    ) -> Result<Option<String>, String> {
        if self.declaration_id.is_empty() || self.name.is_empty() {
            return Err("C++ constant is missing declaration identity".into());
        }
        if !alias_sources.contains(&self.span.file) {
            return Err("C++ constant declaration is outside the locked source closure".into());
        }
        self.span.validate(&self.span.file)?;
        require_native_constant_type(&self.value_type, true, "constant type")?;
        self.value_type.validate_aliases_in(alias_sources)?;
        if matches!(self.value_type, CppType::Integer { signed: false, .. }) {
            let value = validate_uint64_initializer(&self.initializer, &self.span.file)?;
            if self.evaluated_value.parse::<u64>().ok() != Some(value) {
                return Err(format!(
                    "C++ constant `{}` initializer disagrees with its evaluated value",
                    self.name
                ));
            }
            return Ok(None);
        }
        let (dependency, initializer_value) =
            validate_int64_initializer(&self.initializer, &self.span.file, prior_constants)?;
        let evaluated = self
            .evaluated_value
            .parse::<i64>()
            .map_err(|_| format!("unsupported C++ constant value `{}`", self.evaluated_value))?;
        if initializer_value != evaluated {
            return Err(format!(
                "C++ constant `{}` initializer disagrees with its evaluated value",
                self.name
            ));
        }
        Ok(dependency)
    }
}

fn require_native_constant_type(
    value: &CppType,
    is_const: bool,
    label: &str,
) -> Result<(), String> {
    if matches!(value, CppType::Integer { bits: 64, is_const: qualifier, .. } if *qualifier == is_const)
    {
        Ok(())
    } else {
        Err(format!(
            "{label} requires a native {}64-bit integer",
            if is_const { "const " } else { "" }
        ))
    }
}

// This is an independently checked initializer slice, not arbitrary compiler
// evaluation: a uint64 literal or a uint64 cast of a signed int32 literal,
// optionally negated. The cast uses C++'s modulo-2^64 integer conversion.
fn validate_uint64_initializer(expression: &CppExpression, source: &str) -> Result<u64, String> {
    match expression {
        CppExpression::IntegerLiteral {
            value,
            value_type,
            span,
        } => {
            span.validate(source)?;
            require_native_constant_type(value_type, false, "unsigned constant literal")?;
            if !matches!(value_type, CppType::Integer { signed: false, .. }) {
                return Err("unsigned constant literal requires uint64 type".into());
            }
            value
                .parse::<u64>()
                .map_err(|_| "unsigned constant literal is out of range".into())
        }
        CppExpression::IntegralCast {
            value,
            value_type,
            span,
        } => {
            span.validate(source)?;
            require_native_constant_type(value_type, false, "unsigned constant cast")?;
            if !matches!(value_type, CppType::Integer { signed: false, .. }) {
                return Err("unsigned constant cast requires uint64 result".into());
            }
            let signed = match value.as_ref() {
                CppExpression::Binary {
                    operator: CppBinaryOperator::Subtract,
                    left,
                    right,
                    value_type,
                    span,
                } => {
                    span.validate(source)?;
                    require_int32(value_type, false, "negated constant literal")?;
                    if evaluate_int32_literal(left, source)? != 0 {
                        return Err(
                            "unsigned constant cast requires a literal or its negation".into()
                        );
                    }
                    evaluate_int32_literal(right, source)?
                        .checked_neg()
                        .ok_or_else(|| "constant literal negation overflows int32".to_string())?
                }
                literal => evaluate_int32_literal(literal, source)?,
            };
            Ok(i64::from(signed) as u64)
        }
        _ => Err(
            "unsigned constants require a uint64 literal or checked int32 literal conversion"
                .into(),
        ),
    }
}

fn validate_int64_initializer(
    expression: &CppExpression,
    logical_source: &str,
    prior_constants: &BTreeMap<String, &CppConstant>,
) -> Result<(Option<String>, i64), String> {
    match expression {
        CppExpression::IntegralCast {
            value,
            value_type,
            span,
        } => {
            span.validate(logical_source)?;
            require_signed_int64(value_type, true, "constant integral cast result")?;
            Ok((
                None,
                i64::from(evaluate_int32_literal(value, logical_source)?),
            ))
        }
        CppExpression::Binary {
            operator: CppBinaryOperator::Multiply,
            left,
            right,
            value_type,
            span,
        } => {
            span.validate(logical_source)?;
            require_signed_int64(value_type, false, "constant multiplication result")?;
            let CppExpression::IntegralCast {
                value: literal,
                value_type: cast_type,
                span: cast_span,
            } = left.as_ref()
            else {
                return Err(
                    "dependent C++ constant multiplication must cast one integer literal".into(),
                );
            };
            cast_span.validate(logical_source)?;
            require_signed_int64(cast_type, false, "constant multiplication left operand")?;
            let multiplier = i64::from(evaluate_int32_literal(literal, logical_source)?);
            let CppExpression::ConstantReference {
                constant,
                value_type: reference_type,
                span: reference_span,
            } = right.as_ref()
            else {
                return Err(
                    "dependent C++ constant multiplication must reference one prior constant"
                        .into(),
                );
            };
            reference_span.validate(logical_source)?;
            constant.span.validate(logical_source)?;
            let dependency = prior_constants
                .get(&constant.declaration_id)
                .ok_or_else(|| {
                    format!(
                        "C++ constant initializer refers to unknown or later declaration `{}`",
                        constant.declaration_id
                    )
                })?;
            if dependency.name != constant.name {
                return Err(format!(
                    "C++ constant declaration `{}` is named `{}`, not `{}`",
                    constant.declaration_id, dependency.name, constant.name
                ));
            }
            if !same_unqualified_integer_type(&dependency.value_type, reference_type) {
                return Err(format!(
                    "C++ constant reference `{}` has a mismatched value type",
                    constant.name
                ));
            }
            let dependency_value = dependency.evaluated_value.parse::<i64>().map_err(|_| {
                format!(
                    "unsupported C++ constant value `{}`",
                    dependency.evaluated_value
                )
            })?;
            let evaluated = multiplier.checked_mul(dependency_value).ok_or_else(|| {
                "supported C++ constant multiplication overflows signed 64-bit".to_string()
            })?;
            Ok((Some(constant.declaration_id.clone()), evaluated))
        }
        _ => Err(
            "supported C++ constants require a literal leaf or one dependent multiplication".into(),
        ),
    }
}

fn evaluate_int32_literal(expression: &CppExpression, logical_source: &str) -> Result<i32, String> {
    let CppExpression::IntegerLiteral {
        value,
        value_type,
        span,
    } = expression
    else {
        return Err("supported C++ constant cast requires one integer literal".into());
    };
    span.validate(logical_source)?;
    require_int32(value_type, false, "constant literal type")?;
    value
        .parse::<i32>()
        .map_err(|_| format!("unsupported C++ integer literal `{value}`"))
}

impl CppFunction {
    fn validate_constant_references(
        &self,
        logical_source: &str,
        constants: &BTreeMap<String, &CppConstant>,
        referenced_constants: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        validate_statement_constant_references(
            &self.body,
            logical_source,
            constants,
            referenced_constants,
        )
    }
}

fn validate_statement_constant_references(
    statements: &[CppStatement],
    logical_source: &str,
    constants: &BTreeMap<String, &CppConstant>,
    referenced_constants: &mut BTreeSet<String>,
) -> Result<(), String> {
    for statement in statements {
        match statement {
            CppStatement::Unreachable { .. }
            | CppStatement::ThrowIosFailure { .. }
            | CppStatement::TrivialCopy { .. }
            | CppStatement::BaseDestruct { .. }
            | CppStatement::ReturnRecord { .. }
            | CppStatement::ReturnVoid { .. } => {}
            CppStatement::Declare { initializer, .. } => {
                initializer.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::Assign { value, .. }
            | CppStatement::MemberStore { value, .. }
            | CppStatement::Return { value, .. }
            | CppStatement::Throw { value, .. }
            | CppStatement::Assume {
                condition: value, ..
            }
            | CppStatement::LibraryAssert {
                condition: value, ..
            } => {
                value.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::NewObject { fields, .. }
            | CppStatement::ThrowAggregate { fields, .. } => {
                for field in fields {
                    field.value.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
            }
            CppStatement::DeleteObject { pointer, .. } => {
                pointer.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::Store { pointer, value, .. } => {
                pointer.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
                value.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::Scope { body, .. } => {
                validate_statement_constant_references(
                    body,
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::TryCatchInt32 {
                try_body, handler, ..
            } => {
                validate_statement_constant_references(
                    try_body,
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
                validate_statement_constant_references(
                    handler,
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                condition.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
                validate_statement_constant_references(
                    then_branch,
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
                validate_statement_constant_references(
                    else_branch,
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::While {
                condition, body, ..
            } => {
                condition.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
                validate_statement_constant_references(
                    body,
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
            CppStatement::ReturnConstruct { arguments, .. }
            | CppStatement::AssignConstructionCall { arguments, .. }
            | CppStatement::ReturnAggregateCall { arguments, .. }
            | CppStatement::Call { arguments, .. }
            | CppStatement::ReturnCall { arguments, .. }
            | CppStatement::MemberConstruct { arguments, .. }
            | CppStatement::BaseConstruct { arguments, .. } => {
                for argument in arguments {
                    argument.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
            }
            CppStatement::CallStore {
                arguments, value, ..
            } => {
                for argument in arguments {
                    argument.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                value.validate_constant_references(
                    logical_source,
                    constants,
                    referenced_constants,
                )?;
            }
        }
    }
    Ok(())
}

impl CppInitializer {
    fn validate_constant_references(
        &self,
        logical_source: &str,
        constants: &BTreeMap<String, &CppConstant>,
        referenced_constants: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        match self {
            Self::Uninitialized => Ok(()),
            Self::Value { value } => {
                value.validate_constant_references(logical_source, constants, referenced_constants)
            }
            Self::ConstructionCall { arguments, .. }
            | Self::Call { arguments, .. }
            | Self::Constructor { arguments, .. } => {
                for argument in arguments {
                    argument.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                Ok(())
            }
            Self::Aggregate { fields, .. } => {
                for field in fields {
                    field.value.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                Ok(())
            }
        }
    }
}

impl CppCallArgument {
    fn references_place(&self, declaration_id: &str) -> bool {
        match self {
            Self::Value { value } => value.references_place(declaration_id),
            Self::Reference { place } | Self::RecordCopy { place, .. } => {
                place.declaration_id == declaration_id
            }
            Self::Call { arguments, .. } | Self::Construct { arguments, .. } => arguments
                .iter()
                .any(|argument| argument.references_place(declaration_id)),
        }
    }
    fn validate_constant_references(
        &self,
        logical_source: &str,
        constants: &BTreeMap<String, &CppConstant>,
        referenced_constants: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        match self {
            Self::Value { value } => {
                value.validate_constant_references(logical_source, constants, referenced_constants)
            }
            Self::Call { arguments, .. } | Self::Construct { arguments, .. } => {
                for argument in arguments {
                    argument.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                Ok(())
            }
            Self::Reference { .. } | Self::RecordCopy { .. } => Ok(()),
        }
    }
}

impl CppExpression {
    fn validate_constant_references(
        &self,
        logical_source: &str,
        constants: &BTreeMap<String, &CppConstant>,
        referenced_constants: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        match self {
            Self::FunctionAddress { .. } => Ok(()),
            Self::ClosureInstance { captures, .. } => {
                for capture in captures {
                    capture.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                Ok(())
            }
            Self::ObserverCall { arguments, .. } => {
                for argument in arguments {
                    argument.validate_constant_references(
                        logical_source,
                        constants,
                        referenced_constants,
                    )?;
                }
                Ok(())
            }
            Self::ConstantReference {
                constant,
                value_type,
                ..
            } => {
                constant.span.validate(logical_source)?;
                let resolved = constants.get(&constant.declaration_id).ok_or_else(|| {
                    format!(
                        "C++ expression refers to unknown constant declaration `{}`",
                        constant.declaration_id
                    )
                })?;
                if resolved.name != constant.name {
                    return Err(format!(
                        "C++ constant declaration `{}` is named `{}`, not `{}`",
                        constant.declaration_id, resolved.name, constant.name
                    ));
                }
                if !same_unqualified_integer_type(&resolved.value_type, value_type) {
                    return Err(format!(
                        "C++ constant reference `{}` has a mismatched value type",
                        constant.name
                    ));
                }
                referenced_constants.insert(constant.declaration_id.clone());
                Ok(())
            }
            Self::Dereference { pointer, .. }
            | Self::ReferenceBinding {
                address: pointer, ..
            } => pointer.validate_constant_references(
                logical_source,
                constants,
                referenced_constants,
            ),
            Self::LogicalNot { value, .. }
            | Self::IntegralCast { value, .. }
            | Self::EnumCast { value, .. }
            | Self::PointerQualification { value, .. }
            | Self::VoidPointerCast { value, .. }
            | Self::BytePointerCast { value, .. } => {
                value.validate_constant_references(logical_source, constants, referenced_constants)
            }
            Self::Binary { left, right, .. } => {
                left.validate_constant_references(logical_source, constants, referenced_constants)?;
                right.validate_constant_references(logical_source, constants, referenced_constants)
            }
            Self::IntegerLiteral { .. }
            | Self::NullPointer { .. }
            | Self::RuntimeConstantEvaluation { .. }
            | Self::CompilerConstant { .. }
            | Self::Load { .. }
            | Self::AddressOf { .. }
            | Self::MemberLoad { .. } => Ok(()),
        }
    }
}

fn valid_relative_source_path(value: &str) -> bool {
    let path = Path::new(value);
    !value.is_empty()
        && !value.as_bytes().contains(&0)
        && !path.is_absolute()
        && path.components().all(|component| {
            matches!(
                component,
                std::path::Component::Normal(_) | std::path::Component::CurDir
            )
        })
}

fn resolve_reference_type<'a>(
    root: &'a CppType,
    place: &CppPlaceReference,
    records: &'a RecordIndex<'a>,
) -> Result<(&'a CppType, bool), String> {
    super::budget::limit(
        "record field projections",
        place.projections.len(),
        super::budget::MAX_RECORDS,
    )?;
    let root_type = match root {
        CppType::LvalueReference { pointee } => pointee.as_ref(),
        value => value,
    };
    // The record profile forbids const embedded declarations and `mutable`
    // fields, so effective constness propagates from the complete root object.
    let root_const = match root_type {
        CppType::Record { is_const, .. } | CppType::Integer { is_const, .. } => *is_const,
        _ => false,
    };
    let (projected, _) = records.resolve_path(root, &place.projections)?;
    Ok((projected, root_const))
}

fn validate_place_reference<'a>(
    reference: &CppPlaceReference,
    places: &'a ValidationPlaces<'_>,
    logical_source: &str,
) -> Result<&'a CppType, String> {
    if !reference.projections.is_empty() {
        return Err("projected C++ places are unsupported in this operation".into());
    }
    validate_root_reference(reference, places, logical_source)
}

fn validate_root_reference<'a>(
    reference: &CppPlaceReference,
    places: &'a ValidationPlaces<'_>,
    logical_source: &str,
) -> Result<&'a CppType, String> {
    reference.span.validate(logical_source)?;
    let Some((name, value_type)) = places.get(&reference.declaration_id) else {
        return Err(format!(
            "C++ expression refers to unknown declaration `{}`",
            reference.declaration_id
        ));
    };
    if name != &reference.name {
        return Err(format!(
            "C++ declaration `{}` is named `{name}`, not `{}`",
            reference.declaration_id, reference.name
        ));
    }
    Ok(value_type)
}

/// One initializer per field of the record, in declaration order, each of
/// the field's type.
fn validate_aggregate_fields(
    fields: &[CppFieldInitializer],
    declaration_id: &str,
    name: &str,
    places: &ValidationPlaces<'_>,
    records: &RecordIndex<'_>,
    logical_source: &str,
) -> Result<(), String> {
    let record = validate_record_reference(records, declaration_id, name)?;
    if fields.len() != record.fields.len() {
        return Err(format!(
            "C++ aggregate initializer for `{name}` must initialize every field"
        ));
    }
    for (initializer, expected) in fields.iter().zip(&record.fields) {
        initializer.span.validate(logical_source)?;
        initializer.field.span.validate(logical_source)?;
        if initializer.field.record_declaration_id != declaration_id
            || initializer.field.declaration_id != expected.declaration_id
            || initializer.field.name != expected.name
        {
            return Err(format!(
                "C++ aggregate initializer for `{name}` does not follow declaration order"
            ));
        }
        initializer
            .value
            .validate(places, records, logical_source)?;
        if initializer.value.value_type() != &expected.value_type {
            return Err(format!(
                "C++ aggregate initializer for `{}.{}` has a mismatched value type",
                name, expected.name
            ));
        }
    }
    Ok(())
}

fn validate_record_reference<'a>(
    records: &'a BTreeMap<String, &CppRecord>,
    declaration_id: &str,
    name: &str,
) -> Result<&'a CppRecord, String> {
    let record = records.get(declaration_id).ok_or_else(|| {
        format!("C++ type refers to unknown record declaration `{declaration_id}`")
    })?;
    if record.name != name {
        return Err(format!(
            "C++ record declaration `{declaration_id}` is named `{}`, not `{name}`",
            record.name
        ));
    }
    Ok(record)
}

fn validate_member_reference<'a>(
    object: &CppPlaceReference,
    field: &CppFieldReference,
    places: &'a ValidationPlaces<'_>,
    records: &'a RecordIndex<'a>,
    logical_source: &str,
) -> Result<&'a CppType, String> {
    field.span.validate(logical_source)?;
    if field.declaration_id.is_empty()
        || field.record_declaration_id.is_empty()
        || field.name.is_empty()
    {
        return Err("C++ member reference is missing declaration identity".into());
    }
    let object_type = validate_root_reference(object, places, logical_source)?;
    super::budget::limit(
        "record field projections",
        object.projections.len(),
        super::budget::MAX_RECORDS,
    )?;
    for projection in &object.projections {
        projection.span().validate(logical_source)?;
    }
    let (value_type, _) = records.resolve_path(
        object_type,
        object
            .projections
            .iter()
            .map(CppProjection::as_ref)
            .chain(std::iter::once(ProjectionRef::Field(field))),
    )?;
    Ok(value_type)
}

fn require_int32(value: &CppType, allow_const: bool, label: &str) -> Result<(), String> {
    if Scalar::of(value)
        .is_some_and(|scalar| scalar.kind == ScalarKind::Int32 && (allow_const || !scalar.is_const))
    {
        Ok(())
    } else {
        Err(format!("{label} is outside the first C++ `int` slice"))
    }
}

fn require_signed_int64(value: &CppType, allow_const: bool, label: &str) -> Result<(), String> {
    if Scalar::of(value)
        .is_some_and(|scalar| scalar.kind == ScalarKind::Int64 && (allow_const || !scalar.is_const))
    {
        Ok(())
    } else {
        Err(format!(
            "{label} is outside the supported C++ signed 64-bit slice"
        ))
    }
}

fn require_scalar_integer(value: &CppType, label: &str) -> Result<(), String> {
    if Scalar::mutable_kind(value).is_some_and(ScalarKind::is_integer) {
        Ok(())
    } else {
        Err(format!(
            "{label} requires a mutable signed or unsigned 32/64/128-bit integer or unsigned byte"
        ))
    }
}

fn require_integral_scalar(value: &CppType, label: &str) -> Result<(), String> {
    if require_bool(value, false, label).is_ok() {
        Ok(())
    } else {
        require_scalar_integer(value, label)
    }
}

fn require_const_signed_int64(value: &CppType, label: &str) -> Result<(), String> {
    if Scalar::is(value, ScalarKind::Int64, true) {
        Ok(())
    } else {
        Err(format!(
            "{label} is outside the supported C++ `const` signed 64-bit slice"
        ))
    }
}

fn validate_return_types(statements: &[CppStatement], return_type: &CppType) -> Result<(), String> {
    for statement in statements {
        match statement {
            CppStatement::ReturnConstruct { value_type, .. }
            | CppStatement::ReturnAggregateCall { value_type, .. }
            | CppStatement::ReturnRecord { value_type, .. }
                if value_type != return_type =>
            {
                return Err("C++ record return does not match the function return type".into());
            }
            CppStatement::ReturnVoid { .. } if *return_type != CppType::Void => {
                return Err("C++ value-free return requires a void function".into());
            }
            CppStatement::Return { value, .. }
                if !same_scalar_type(value.value_type(), return_type) =>
            {
                return Err("C++ return value does not match the function return type".into());
            }
            CppStatement::ReturnCall { value_type, .. }
                if !same_scalar_type(value_type, return_type) =>
            {
                return Err("C++ return-call value does not match the function return type".into());
            }
            CppStatement::Scope { body, .. } => validate_return_types(body, return_type)?,
            CppStatement::TryCatchInt32 {
                try_body, handler, ..
            } => {
                validate_return_types(try_body, return_type)?;
                validate_return_types(handler, return_type)?;
            }
            CppStatement::If {
                then_branch,
                else_branch,
                ..
            } => {
                validate_return_types(then_branch, return_type)?;
                validate_return_types(else_branch, return_type)?;
            }
            CppStatement::While { body, .. } => validate_return_types(body, return_type)?,
            _ => {}
        }
    }
    Ok(())
}

fn validate_trivial_record_value(
    records: &RecordIndex<'_>,
    declaration_id: &str,
    name: &str,
) -> Result<(), String> {
    let mut pending = vec![validate_record_reference(records, declaration_id, name)?];
    let mut checked = BTreeSet::new();
    while let Some(record) = pending.pop() {
        if !checked.insert(&record.declaration_id) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        if record.is_layout_free() {
            return Err(format!(
                "C++ record `{}` has no layout for a by-value operation",
                record.name
            ));
        }
        if record.base.is_some() || record.destructor.is_some() {
            return Err("C++ trivial copies require records without base subobjects or nontrivial destruction".into());
        }
        for field in &record.fields {
            crate::instrumentation::record_deterministic_work(1);
            if let CppType::Record {
                declaration_id,
                name,
                ..
            } = &field.value_type
            {
                pending.push(validate_record_reference(records, declaration_id, name)?);
            }
        }
    }
    Ok(())
}

fn require_function_return_type(
    value: &CppType,
    records: &RecordIndex<'_>,
    label: &str,
) -> Result<(), String> {
    if let CppType::Record {
        declaration_id,
        name,
        is_const: false,
    } = value
    {
        validate_trivial_record_value(records, declaration_id, name)
    } else if let Some((declaration_id, name, _)) = super::scalar::record_referent(value)
        && (matches!(value, CppType::LvalueReference { .. })
            || super::scalar::record_pointee(value).is_some())
    {
        let record = validate_record_reference(records, declaration_id, name)?;
        if record.is_layout_free() {
            return Err(format!(
                "C++ record `{name}` has no layout for a return value"
            ));
        }
        Ok(())
    } else {
        require_return_value_type(value, label)
    }
}

fn require_return_value_type(value: &CppType, label: &str) -> Result<(), String> {
    if require_scalar_integer(value, label).is_ok()
        || require_native_object_pointer(value, label).is_ok()
        || super::scalar::record_pointee(value).is_some()
        || super::scalar::reference_element(value).is_some()
        || (matches!(value, CppType::LvalueReference { .. })
            && super::scalar::record_referent(value).is_some())
        || matches!(value, CppType::Pointer { pointee } if Scalar::pointer_element(pointee, true).is_some())
        || matches!(
            value,
            CppType::Parameter {
                is_const: false,
                ..
            }
        )
    {
        Ok(())
    } else {
        require_bool(value, false, label)
    }
}

fn require_native_pointer_element(
    value: &CppType,
    allow_const: bool,
    label: &str,
) -> Result<(), String> {
    Scalar::pointer_element(value, allow_const)
        .map(|_| ())
        .ok_or_else(|| {
            format!("{label} requires a supported native int32, uint32 or unsigned-byte pointee")
        })
}

/// A pointer as a value that is loaded, assigned, passed or returned: a
/// native object pointer, or a pointer to a simple record, `Node*`, which
/// only `p->field` reads through.
fn require_object_pointer_value(value: &CppType, label: &str) -> Result<(), String> {
    if super::scalar::record_pointee(value).is_some() {
        Ok(())
    } else {
        require_native_object_pointer(value, label)
    }
}

fn require_native_object_pointer(value: &CppType, label: &str) -> Result<(), String> {
    match value {
        _ if super::scalar::void_pointer(value).is_some() => Ok(()),
        CppType::Pointer { pointee } => require_native_pointer_element(pointee, true, label),
        _ => Err(format!(
            "{label} requires a supported native object pointer"
        )),
    }
}

fn require_bool(value: &CppType, allow_const: bool, label: &str) -> Result<(), String> {
    if Scalar::of(value)
        .is_some_and(|scalar| scalar.kind == ScalarKind::Bool && (allow_const || !scalar.is_const))
    {
        Ok(())
    } else {
        Err(format!("{label} is outside the supported C++ `bool` slice"))
    }
}

/// A pointer to a function whose parameters and result are scalars or
/// native element pointers, the only function pointers the profile calls.
pub(super) fn require_function_pointer(value_type: &CppType, context: &str) -> Result<(), String> {
    let Some((return_type, parameters)) = value_type.callback() else {
        return Err(format!(
            "C++ {context} requires a mutable function-pointer type"
        ));
    };
    let callback_value = |value_type: &CppType| {
        Scalar::of(value_type).is_some_and(|scalar| !scalar.is_const)
            || matches!(value_type, CppType::Pointer { pointee }
                if require_native_pointer_element(pointee, true, context).is_ok())
    };
    if !(matches!(return_type, CppType::Void) || callback_value(return_type))
        || !parameters.iter().all(callback_value)
    {
        return Err(format!(
            "C++ {context} has a function type outside the scalar and native-pointer profile"
        ));
    }
    Ok(())
}

/// Two function-pointer types with the same parameter and result types.
fn same_function_pointer_type(left: &CppType, right: &CppType) -> bool {
    let (Some((left_return, left_parameters)), Some((right_return, right_parameters))) =
        (left.callback(), right.callback())
    else {
        return false;
    };
    let same = |left: &CppType, right: &CppType| {
        crate::instrumentation::record_deterministic_work(1);
        matches!((left, right), (CppType::Void, CppType::Void)) || same_scalar_type(left, right)
    };
    same(left_return, right_return)
        && left_parameters.len() == right_parameters.len()
        && left_parameters
            .iter()
            .zip(right_parameters)
            .all(|(left, right)| same(left, right))
}

/// Written lambda sites from the compiler's checked call references. Frozen
/// captures still tag call operators with an ordinal path segment. Use that
/// tag only to identify lambda declarations, and join by declaration ID.
pub(super) fn lambda_paths(export: &CppExport) -> Result<BTreeMap<&str, String>, String> {
    let functions = export.functions.iter().chain(&export.reachable_functions);
    let lambdas = functions
        .clone()
        .filter(|function| {
            function
                .path
                .last()
                .is_some_and(|segment| segment.starts_with("(lambda#"))
        })
        .map(|function| function.declaration_id.as_str())
        .collect::<BTreeSet<_>>();
    if lambdas.is_empty() {
        return Ok(BTreeMap::new());
    }
    let receivers = functions
        .clone()
        .filter(|function| {
            matches!(function.function_kind, CppFunctionKind::Method { .. })
                && function.receiver().is_some()
        })
        .map(|function| function.declaration_id.as_str())
        .collect::<BTreeSet<_>>();
    let owners = functions
        .clone()
        .filter(|function| lambdas.contains(function.declaration_id.as_str()))
        .filter_map(|function| function.path.split_last().map(|(_, owner)| owner))
        .collect::<BTreeSet<_>>();
    let mut paths = BTreeMap::new();
    for function in functions.filter(|function| owners.contains(function.path.as_slice())) {
        collect_lambda_sites(
            function.body.iter(),
            &function.path.join("::"),
            &lambdas,
            &receivers,
            &mut Vec::new(),
            &mut paths,
        )?;
    }
    if let Some(id) = lambdas.into_iter().find(|id| !paths.contains_key(id)) {
        return Err(format!(
            "C++ capture does not identify a written expression for lambda declaration `{id}`"
        ));
    }
    Ok(paths)
}

fn collect_lambda_sites<'a>(
    statements: impl IntoIterator<Item = &'a CppStatement>,
    owner: &str,
    lambdas: &BTreeSet<&str>,
    receivers: &BTreeSet<&str>,
    path: &mut Vec<usize>,
    sites: &mut BTreeMap<&'a str, String>,
) -> Result<(), String> {
    for (statement_index, statement) in statements.into_iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        path.push(statement_index);
        let mut calls = Vec::new();
        let mut children = Vec::new();
        collect_calls_in(
            std::slice::from_ref(statement),
            &mut calls,
            &mut |body, _| children.extend(body),
        );
        let mut calls = calls
            .into_iter()
            .filter_map(|call| match call {
                CollectedCall::Ordinary {
                    callee, arguments, ..
                }
                | CollectedCall::Constructor {
                    callee, arguments, ..
                }
                | CollectedCall::ReturnedConstructor {
                    callee, arguments, ..
                }
                | CollectedCall::MemberConstructor {
                    callee, arguments, ..
                }
                | CollectedCall::BaseConstructor {
                    callee, arguments, ..
                } => Some((callee, arguments)),
                _ => None,
            })
            .map(|(callee, arguments)| {
                // Inner calls finish before their enclosing call. Sibling calls
                // use the capture's written order.
                let end = std::iter::once(&callee.span)
                    .chain(arguments.iter().map(lambda_argument_span))
                    .map(|span| (span.end_line, span.end_column))
                    .max()
                    .expect("a written call has a callee");
                let start = (callee.span.start_line, callee.span.start_column);
                ((end, std::cmp::Reverse(start)), callee, arguments)
            })
            .collect::<Vec<_>>();
        calls.sort_by_key(|(position, _, _)| *position);
        for (index, (_, callee, arguments)) in calls.into_iter().enumerate() {
            let offset = usize::from(receivers.contains(callee.declaration_id.as_str()));
            for (argument, value) in arguments.iter().skip(offset).enumerate() {
                if let CppCallArgument::Value { value } = value {
                    record_lambda_site(
                        value,
                        owner,
                        path,
                        Some((index, argument)),
                        lambdas,
                        sites,
                    )?;
                }
            }
        }
        if let CppStatement::Declare {
            initializer: CppInitializer::Value { value },
            ..
        } = statement
        {
            record_lambda_site(value, owner, path, None, lambdas, sites)?;
        }
        collect_lambda_sites(children, owner, lambdas, receivers, path, sites)?;
        path.pop();
    }
    Ok(())
}

fn lambda_argument_span(argument: &CppCallArgument) -> &CppSpan {
    match argument {
        CppCallArgument::Value { value } => match value {
            CppExpression::RuntimeConstantEvaluation { span, .. }
            | CppExpression::LogicalNot { span, .. }
            | CppExpression::ObserverCall { span, .. }
            | CppExpression::IntegerLiteral { span, .. }
            | CppExpression::NullPointer { span, .. }
            | CppExpression::CompilerConstant { span, .. }
            | CppExpression::ConstantReference { span, .. }
            | CppExpression::Load { span, .. }
            | CppExpression::AddressOf { span, .. }
            | CppExpression::ReferenceBinding { span, .. }
            | CppExpression::Dereference { span, .. }
            | CppExpression::MemberLoad { span, .. }
            | CppExpression::IntegralCast { span, .. }
            | CppExpression::EnumCast { span, .. }
            | CppExpression::PointerQualification { span, .. }
            | CppExpression::VoidPointerCast { span, .. }
            | CppExpression::BytePointerCast { span, .. }
            | CppExpression::Binary { span, .. }
            | CppExpression::FunctionAddress { span, .. }
            | CppExpression::ClosureInstance { span, .. } => span,
        },
        CppCallArgument::Reference { place } => &place.span,
        CppCallArgument::RecordCopy { span, .. }
        | CppCallArgument::Call { span, .. }
        | CppCallArgument::Construct { span, .. } => span,
    }
}

fn record_lambda_site<'a>(
    value: &'a CppExpression,
    owner: &str,
    statements: &[usize],
    argument: Option<(usize, usize)>,
    lambdas: &BTreeSet<&str>,
    sites: &mut BTreeMap<&'a str, String>,
) -> Result<(), String> {
    let function = match value {
        CppExpression::FunctionAddress { function, .. }
        | CppExpression::ClosureInstance { function, .. } => function,
        _ => return Ok(()),
    };
    let id = function.declaration_id.as_str();
    if lambdas.contains(id) {
        let path = super::names::lambda_name(owner, statements, argument);
        if let Some(previous) = sites.insert(id, path.clone())
            && previous != path
        {
            return Err(format!(
                "C++ lambda declaration `{id}` has two written expression paths"
            ));
        }
    }
    Ok(())
}

/// The `&f` values a call passes.
fn function_addresses(arguments: &[CppCallArgument]) -> impl Iterator<Item = &CppExpression> {
    arguments.iter().filter_map(|argument| match argument {
        CppCallArgument::Value {
            value: value @ (CppExpression::FunctionAddress { .. } | CppExpression::ClosureInstance { .. }),
        } => Some(value),
        _ => None,
    })
}

/// `&f` names a reachable, non-throwing free or static member function of
/// exactly the pointer's type. Its body is validated as a root of its own:
/// the call it will receive is through a pointer, outside the static graph.
fn validate_function_address(
    address: &CppExpression,
    functions: &BTreeMap<String, &CppFunction>,
    records: &RecordIndex<'_>,
    exception_behavior: CppExceptionBehavior,
    visiting: &mut Vec<String>,
    visited: &mut BTreeMap<String, (usize, bool)>,
) -> Result<(), String> {
    // A closure creation names a lambda whose leading parameters are its
    // captures, of the captured values' types; its callable type is the
    // lambda's other parameters and result.
    let (reference, value_type, captures) = match address {
        CppExpression::FunctionAddress {
            function,
            value_type,
            ..
        } => (function, value_type, &[][..]),
        CppExpression::ClosureInstance {
            function,
            captures,
            value_type,
            ..
        } => (function, value_type, captures.as_slice()),
        _ => unreachable!("collected function addresses"),
    };
    let target = functions.get(&reference.declaration_id).ok_or_else(|| {
        format!(
            "C++ function address `&{}` refers to missing reachable definition",
            reference.name
        )
    })?;
    if target.name != reference.name {
        return Err(format!(
            "C++ declaration `{}` is named `{}`, not `{}`",
            reference.declaration_id, target.name, reference.name
        ));
    }
    if !matches!(
        target.function_kind,
        CppFunctionKind::Free | CppFunctionKind::StaticMethod { .. }
    ) || !target.declared_noexcept
        || target.is_interface_only()
    {
        return Err(format!(
            "C++ function address `&{}` requires a noexcept free or static member function \
             of the program",
            target.name
        ));
    }
    if target.closure_captures != captures.len()
        || target.parameters.len() < captures.len()
        || target
            .parameters
            .iter()
            .zip(captures)
            .any(|(parameter, capture)| {
                !same_scalar_type(&parameter.value_type, capture.value_type())
            })
    {
        return Err(format!(
            "C++ closure creation does not capture `{}`'s captures",
            target.name
        ));
    }
    let signature = CppType::Function {
        return_type: Box::new(target.return_type.clone()),
        parameters: target.parameters[captures.len()..]
            .iter()
            .map(|parameter| parameter.value_type.clone())
            .collect(),
    }
    .ptr();
    if !same_function_pointer_type(&signature, value_type) {
        return Err(format!(
            "C++ function address `&{}` does not have its function's type",
            target.name
        ));
    }
    if !visiting.contains(&reference.declaration_id) {
        validate_reachable_calls(
            &reference.declaration_id,
            functions,
            records,
            exception_behavior,
            visiting,
            visited,
        )?;
    }
    Ok(())
}

/// A call through a function-pointer parameter or local: the variable has a
/// function-pointer type, its arguments match the pointee's parameters, and
/// its result, if kept, the pointee's result. Only a statement call, a local
/// initialized by the call, and a returned call go through a pointer.
fn validate_pointer_call(
    places: &FunctionPlaces<'_>,
    function: &CppFunction,
    call: &CollectedCall<'_>,
    records: &RecordIndex<'_>,
) -> Result<(), String> {
    let CollectedCall::Ordinary {
        callee,
        arguments,
        destination,
        observer: false,
        pointer_admitted: true,
        ..
    } = call
    else {
        return Err(format!(
            "a call through a C++ function pointer in `{}` is supported as a statement, an \
             initializer or a return value only",
            function.name
        ));
    };
    let Some(pointer) = places
        .place_type(&callee.declaration_id)
        .filter(|p| p.is_function_pointer())
    else {
        return Err(format!(
            "C++ call through `{}` requires a function-pointer parameter or local",
            callee.name
        ));
    };
    require_function_pointer(pointer, "called function pointer")?;
    let (return_type, parameters) = pointer.callback().expect("checked callback signature");
    if destination.is_some_and(|value| {
        !same_scalar_type(&super::scalar::scalar_value_type(value), return_type)
    }) {
        return Err("C++ call result does not match its capture or return type".into());
    }
    // The pointee's parameters are unnamed; a diagnostic names each by its
    // position.
    let names = (1..=parameters.len())
        .map(|position| format!("#{position}"))
        .collect::<Vec<_>>();
    let parameters = names
        .iter()
        .map(String::as_str)
        .zip(parameters)
        .collect::<Vec<_>>();
    validate_argument_types(places, &callee.name, &parameters, arguments, records)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cleanup_span() -> CppSpan {
        CppSpan {
            file: "fixture.cpp".into(),
            start_line: 1,
            start_column: 1,
            end_line: 1,
            end_column: 2,
        }
    }

    fn signed_integer(bits: u32, is_const: bool) -> CppType {
        CppType::Integer {
            bits,
            signed: true,
            is_const,
            source_aliases: Vec::new(),
        }
    }

    #[test]
    fn null_pointer_literals_require_the_supported_pointer_type() {
        let places = validation_places([]);
        let records = RecordIndex::default();
        let validate = |value_type| {
            CppExpression::NullPointer {
                value_type,
                span: cleanup_span(),
            }
            .validate(&places, &records, "fixture.cpp")
        };
        assert!(
            validate(CppType::Pointer {
                pointee: Box::new(signed_integer(32, false))
            })
            .is_ok()
        );
        assert!(
            validate(CppType::Pointer {
                pointee: Box::new(signed_integer(32, true))
            })
            .is_ok()
        );
        for value_type in [
            signed_integer(32, false),
            CppType::Pointer {
                pointee: Box::new(signed_integer(64, false)),
            },
            CppType::LvalueReference {
                pointee: Box::new(signed_integer(32, false)),
            },
        ] {
            assert!(validate(value_type).is_err());
        }
        let mut malformed = serde_json::to_value(CppExpression::NullPointer {
            value_type: CppType::Pointer {
                pointee: Box::new(signed_integer(32, false)),
            },
            span: cleanup_span(),
        })
        .unwrap();
        malformed["address"] = serde_json::json!(4);
        assert!(serde_json::from_value::<CppExpression>(malformed).is_err());
    }

    fn return_call() -> CppStatement {
        CppStatement::ReturnCall {
            callee: CppFunctionReference {
                through_pointer: false,
                qualified: false,
                declaration_id: "callee".into(),
                name: "callee".into(),
                span: cleanup_span(),
            },
            arguments: vec![],
            value_type: signed_integer(32, false),
            conversions: vec![],
            cleanups: vec![],
            span: cleanup_span(),
        }
    }

    #[test]
    fn forged_assumptions_cannot_bypass_totality_type_or_place_checks() {
        let places = validation_places([
            ("n".into(), ("n".into(), signed_integer(32, false))),
            (
                "r".into(),
                (
                    "r".into(),
                    CppType::LvalueReference {
                        pointee: Box::new(signed_integer(32, false)),
                    },
                ),
            ),
        ]);
        let literal = || CppExpression::IntegerLiteral {
            value: "0".into(),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let load = |id: &str| CppExpression::Load {
            place: CppPlaceReference {
                projections: Vec::new(),
                declaration_id: id.into(),
                name: id.into(),
                span: cleanup_span(),
            },
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let assume = |left| CppStatement::Assume {
            condition: CppExpression::Binary {
                operator: CppBinaryOperator::GreaterThan,
                left: Box::new(left),
                right: Box::new(literal()),
                value_type: CppType::Boolean {
                    bits: 8,
                    is_const: false,
                },
                span: cleanup_span(),
            },
            span: cleanup_span(),
        };
        let validate = |statement: &CppStatement| {
            statement.validate(&places, &RecordIndex::default(), "fixture.cpp")
        };
        validate(&assume(load("n"))).unwrap();
        assert!(
            validate(&assume(load("r")))
                .unwrap_err()
                .contains("total scalar condition")
        );
        let partial = CppExpression::Binary {
            operator: CppBinaryOperator::Divide,
            left: Box::new(load("n")),
            right: Box::new(literal()),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        assert!(
            validate(&assume(partial))
                .unwrap_err()
                .contains("total scalar condition")
        );
        assert!(
            validate(&assume(load("unknown")))
                .unwrap_err()
                .contains("unknown declaration")
        );
        let non_boolean = CppStatement::Assume {
            condition: literal(),
            span: cleanup_span(),
        };
        assert!(
            validate(&non_boolean)
                .unwrap_err()
                .contains("assumption condition")
        );
    }

    #[test]
    fn recursive_metadata_is_checked_before_unsupported_nested_scope_policy() {
        let span = cleanup_span();
        let literal = CppExpression::IntegerLiteral {
            value: "1".into(),
            value_type: signed_integer(32, false),
            span: span.clone(),
        };
        let mut function = CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: "root".into(),
            name: "root".into(),
            path: vec!["root".into()],
            function_kind: CppFunctionKind::Free,
            return_type: signed_integer(32, false),
            parameters: vec![],
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: span.clone(),
            body: vec![CppStatement::If {
                condition: CppCondition::Expression(CppExpression::IntegralCast {
                    value: Box::new(literal.clone()),
                    value_type: CppType::Boolean {
                        bits: 8,
                        is_const: false,
                    },
                    span: span.clone(),
                }),
                then_branch: vec![CppStatement::Scope {
                    body: vec![CppStatement::Return {
                        value: literal,
                        cleanups: vec![],
                        span: span.clone(),
                    }],
                    cleanups: vec![],
                    span: span.clone(),
                }],
                else_branch: vec![],
                span,
            }],
        };
        let sources = BTreeSet::from(["fixture.cpp".into()]);
        super::super::validity::check_function(&function, "fixture.cpp", &sources).unwrap();
        let validate = |function: &CppFunction| {
            function.validate(
                "fixture.cpp",
                &sources,
                &RecordIndex::default(),
                false,
                CppExceptionBehavior::NormalOnly,
            )
        };
        assert!(validate(&function).unwrap_err().contains("nested scope"));
        let CppStatement::If { then_branch, .. } = &mut function.body[0] else {
            unreachable!()
        };
        let CppStatement::Scope { body, .. } = &mut then_branch[0] else {
            unreachable!()
        };
        let CppStatement::Return { span, .. } = &mut body[0] else {
            unreachable!()
        };
        span.start_line = 0;
        assert!(
            validate(&function)
                .unwrap_err()
                .contains("invalid C++ source span")
        );
    }

    #[test]
    fn lexical_place_environments_borrow_outer_storage_and_own_only_scope_deltas() {
        for (outer_count, sibling_count) in [(4, 4), (32, 16), (256, 64), (2048, 256)] {
            let mut outer = ValidationPlaces::new();
            for index in 0..outer_count {
                let id = format!("outer-{index}");
                assert!(outer.insert_name(id.clone()));
                assert!(
                    outer
                        .insert(id.clone(), (id, signed_integer(32, false)))
                        .is_ok()
                );
            }
            let outer_place = outer.get("outer-0").unwrap();
            let mut owned_entries = 0;
            for _ in 0..sibling_count {
                let mut scope = outer.child();
                assert!(scope.declarations.is_empty());
                assert!(scope.names.is_empty());
                assert!(std::ptr::eq(scope.parent.unwrap(), &outer));
                // A lookup returns the original tuple and type, even after
                // adding local declarations. Nothing copies an outer type.
                for index in 0..2 {
                    let id = format!("local-{index}");
                    assert!(scope.insert_name(id.clone()));
                    assert!(
                        scope
                            .insert(id.clone(), (id, signed_integer(32, false)))
                            .is_ok()
                    );
                }
                assert!(std::ptr::eq(scope.get("outer-0").unwrap(), outer_place));
                assert!(scope.contains_name("outer-0"));
                assert!(!scope.insert_name("outer-0".into()));
                assert!(
                    scope
                        .insert(
                            "outer-0".into(),
                            ("wrong".into(), signed_integer(64, false))
                        )
                        .is_err()
                );
                assert!(std::ptr::eq(scope.get("outer-0").unwrap(), outer_place));
                owned_entries += scope.declarations.len();
                assert_eq!(scope.names.len(), 2);
                // Deeper lexical lookup and shadow checking use the same
                // parent chain, without copying either enclosing scope.
                let nested = scope.child();
                assert!(std::ptr::eq(nested.get("outer-0").unwrap(), outer_place));
                assert!(nested.contains_name("local-0"));
                assert!(nested.declarations.is_empty());
            }
            assert_eq!(owned_entries, sibling_count * 2);
            assert_eq!(outer.declarations.len(), outer_count);
            assert_eq!(outer.names.len(), outer_count);
            assert!(outer.get("local-0").is_none());
            assert!(!outer.contains_name("local-0"));
            let sibling = outer.child();
            let reference = CppPlaceReference {
                projections: Vec::new(),
                declaration_id: "local-0".into(),
                name: "local-0".into(),
                span: cleanup_span(),
            };
            assert!(
                validate_place_reference(&reference, &sibling, "fixture.cpp")
                    .unwrap_err()
                    .contains("unknown declaration")
            );
            let forged_name = CppPlaceReference {
                projections: Vec::new(),
                declaration_id: "outer-0".into(),
                name: "forged".into(),
                span: cleanup_span(),
            };
            assert!(
                validate_place_reference(&forged_name, &sibling, "fixture.cpp")
                    .unwrap_err()
                    .contains("is named")
            );
        }
    }

    fn validation_places<const N: usize>(
        entries: [(String, (String, CppType)); N],
    ) -> ValidationPlaces<'static> {
        let mut places = ValidationPlaces::new();
        for (id, (name, value_type)) in entries {
            assert!(places.insert_name(name.clone()));
            assert!(places.insert(id, (name, value_type)).is_ok());
        }
        places
    }

    #[test]
    fn static_helper_artifacts_require_class_identity_and_scalar_signature() {
        let mut function = CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: "static_function".into(),
            name: "Math_echo".into(),
            path: vec!["Math_echo".into()],
            function_kind: CppFunctionKind::StaticMethod {
                record_declaration_id: "Math_class".into(),
                record_name: "Math".into(),
            },
            return_type: signed_integer(32, false),
            parameters: vec![CppPlace {
                declaration_id: "value".into(),
                name: "value".into(),
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            }],
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body: vec![CppStatement::Return {
                value: CppExpression::IntegerLiteral {
                    value: "7".into(),
                    value_type: signed_integer(32, false),
                    span: cleanup_span(),
                },
                cleanups: vec![],
                span: cleanup_span(),
            }],
        };
        let validate = |function: &CppFunction| {
            function.validate(
                "fixture.cpp",
                &BTreeSet::from(["fixture.cpp".into()]),
                &RecordIndex::default(),
                false,
                CppExceptionBehavior::NormalOnly,
            )
        };
        validate(&function).unwrap();
        function.name = "Other_echo".into();
        assert!(validate(&function).unwrap_err().contains("class identity"));
        function.name = "Math_echo".into();
        function.parameters[0].value_type = CppType::LvalueReference {
            pointee: Box::new(signed_integer(32, false)),
        };
        assert!(
            validate(&function)
                .unwrap_err()
                .contains("static helper parameter")
        );
        function.parameters[0].value_type = signed_integer(32, false);
        function.return_type = CppType::Void;
        assert!(
            validate(&function)
                .unwrap_err()
                .contains("static helper return type")
        );
        function.return_type = signed_integer(32, false);
        if let CppFunctionKind::StaticMethod {
            record_declaration_id,
            ..
        } = &mut function.function_kind
        {
            record_declaration_id.clear();
        }
        assert!(validate(&function).unwrap_err().contains("class identity"));
    }

    #[test]
    fn nested_call_sibling_artifacts_require_stable_scalar_storage_and_total_expressions() {
        let places = validation_places([
            (
                "scalar".into(),
                ("scalar".into(), signed_integer(32, false)),
            ),
            (
                "borrow".into(),
                (
                    "borrow".into(),
                    CppType::LvalueReference {
                        pointee: Box::new(signed_integer(32, false)),
                    },
                ),
            ),
        ]);
        let load = |id: &str| CppExpression::Load {
            place: CppPlaceReference {
                projections: Vec::new(),
                declaration_id: id.into(),
                name: id.into(),
                span: cleanup_span(),
            },
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        assert!(stable_scalar_argument(&load("scalar"), &places));
        assert!(!stable_scalar_argument(&load("borrow"), &places));
        let literal = CppExpression::IntegerLiteral {
            value: "7".into(),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        assert!(stable_scalar_argument(&literal, &places));
        assert!(!stable_scalar_argument(
            &CppExpression::Binary {
                operator: CppBinaryOperator::Add,
                left: Box::new(literal.clone()),
                right: Box::new(literal.clone()),
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            },
            &places
        ));
        let mut call = return_call();
        let CppStatement::ReturnCall { arguments, .. } = &mut call else {
            unreachable!()
        };
        arguments.push(CppCallArgument::Call {
            callee: CppFunctionReference {
                through_pointer: false,
                qualified: false,
                declaration_id: "inner".into(),
                name: "inner".into(),
                span: cleanup_span(),
            },
            arguments: vec![],
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        });
        arguments.push(CppCallArgument::Value {
            value: load("scalar"),
        });
        assert!(
            call.validate(&places, &RecordIndex::default(), "fixture.cpp")
                .is_ok()
        );
        let CppStatement::ReturnCall { arguments, .. } = &mut call else {
            unreachable!()
        };
        arguments[1] = CppCallArgument::Value {
            value: load("borrow"),
        };
        assert!(
            call.validate(&places, &RecordIndex::default(), "fixture.cpp")
                .unwrap_err()
                .contains("evaluation order")
        );
    }

    #[test]
    fn field_sibling_artifacts_require_a_scalar_isolated_input_call() {
        let record = CppRecord {
            byte_template_arguments: vec![],
            declaration_id: "record".into(),
            name: "Box".into(),
            size_bytes: 4,
            alignment_bytes: 4,
            destructor: None,
            span: cleanup_span(),
            base: None,
            polymorphic: false,
            path: Vec::new(),
            fields: vec![CppField {
                declaration_id: "field".into(),
                name: "value".into(),
                value_type: signed_integer(32, false),
                offset_bytes: 0,
                size_bytes: 4,
                span: cleanup_span(),
            }],
        };
        let records = RecordIndex::new(BTreeMap::from([("record".into(), &record)]));
        let places = validation_places([
            (
                "box".into(),
                (
                    "box".into(),
                    CppType::LvalueReference {
                        pointee: Box::new(CppType::Record {
                            declaration_id: "record".into(),
                            name: "Box".into(),
                            is_const: false,
                        }),
                    },
                ),
            ),
            (
                "borrow".into(),
                (
                    "borrow".into(),
                    CppType::LvalueReference {
                        pointee: Box::new(signed_integer(32, false)),
                    },
                ),
            ),
        ]);
        let reference = |id: &str| CppPlaceReference {
            projections: Vec::new(),
            declaration_id: id.into(),
            name: id.into(),
            span: cleanup_span(),
        };
        let callee = CppFunctionReference {
            through_pointer: false,
            qualified: false,
            declaration_id: "inner".into(),
            name: "inner".into(),
            span: cleanup_span(),
        };
        let value = CppCallArgument::Value {
            value: CppExpression::IntegerLiteral {
                value: "7".into(),
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            },
        };
        let inner = |arguments| CppCallArgument::Call {
            callee: callee.clone(),
            arguments,
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let field = CppCallArgument::Value {
            value: CppExpression::MemberLoad {
                object: reference("box"),
                field: CppFieldReference {
                    record_declaration_id: "record".into(),
                    declaration_id: "field".into(),
                    name: "value".into(),
                    span: cleanup_span(),
                },
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            },
        };
        let validate = |argument| {
            validate_call(
                &callee,
                &[argument, field.clone()],
                &cleanup_span(),
                &places,
                &records,
                "fixture.cpp",
            )
        };
        validate(inner(vec![value.clone()])).unwrap();
        for hostile in [
            CppCallArgument::Reference {
                place: reference("borrow"),
            },
            CppCallArgument::Value {
                value: CppExpression::AddressOf {
                    place: reference("borrow"),
                    value_type: CppType::Pointer {
                        pointee: Box::new(signed_integer(32, false)),
                    },
                    span: cleanup_span(),
                },
            },
            inner(vec![value]),
        ] {
            assert!(
                validate(inner(vec![hostile]))
                    .unwrap_err()
                    .contains("evaluation order")
            );
        }
    }

    #[test]
    fn nested_call_artifacts_validate_capture_types_order_and_reachable_graph() {
        let nested = CppCallArgument::Call {
            callee: CppFunctionReference {
                through_pointer: false,
                qualified: false,
                declaration_id: "inner".into(),
                name: "inner".into(),
                span: cleanup_span(),
            },
            arguments: vec![],
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let mut call = return_call();
        let CppStatement::ReturnCall { arguments, .. } = &mut call else {
            unreachable!()
        };
        arguments.push(nested.clone());
        assert!(
            call.validate(
                &ValidationPlaces::new(),
                &RecordIndex::default(),
                "fixture.cpp"
            )
            .is_ok()
        );
        let mut invalid = call.clone();
        let CppStatement::ReturnCall { arguments, .. } = &mut invalid else {
            unreachable!()
        };
        arguments.push(nested.clone());
        assert!(
            invalid
                .validate(
                    &ValidationPlaces::new(),
                    &RecordIndex::default(),
                    "fixture.cpp"
                )
                .unwrap_err()
                .contains("evaluation order")
        );
        let mut invalid = nested.clone();
        let CppCallArgument::Call { value_type, .. } = &mut invalid else {
            unreachable!()
        };
        *value_type = CppType::Void;
        assert!(
            invalid
                .validate(
                    &ValidationPlaces::new(),
                    &RecordIndex::default(),
                    "fixture.cpp"
                )
                .is_err()
        );
        let function = |name: &str, body, parameters| CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: name.into(),
            name: name.into(),
            path: vec![name.into()],
            function_kind: CppFunctionKind::Free,
            return_type: signed_integer(32, false),
            parameters,
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body,
        };
        let caller = function("caller", vec![call], vec![]);
        let callee = function(
            "callee",
            vec![],
            vec![CppPlace {
                declaration_id: "parameter".into(),
                name: "parameter".into(),
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            }],
        );
        let inner = function("inner", vec![], vec![]);
        let validate = |inner: &CppFunction| {
            validate_reachable_calls(
                "caller",
                &BTreeMap::from([
                    ("caller".into(), &caller),
                    ("callee".into(), &callee),
                    ("inner".into(), inner),
                ]),
                &RecordIndex::default(),
                CppExceptionBehavior::NormalOnly,
                &mut Vec::new(),
                &mut BTreeMap::new(),
            )
        };
        assert!(validate(&inner).is_ok());
        let mut changed = inner.clone();
        changed.return_type = signed_integer(64, false);
        assert!(validate(&changed).unwrap_err().contains("call result"));
        changed = inner.clone();
        changed.name = "wrong".into();
        assert!(validate(&changed).unwrap_err().contains("is named"));
        changed = inner;
        let mut recursive = return_call();
        let CppStatement::ReturnCall { callee, .. } = &mut recursive else {
            unreachable!()
        };
        callee.declaration_id = "caller".into();
        callee.name = "caller".into();
        changed.body.push(recursive);
        assert!(validate(&changed).unwrap_err().contains("recursive"));
    }

    #[test]
    fn nested_call_graph_validation_is_shared_by_initializers_and_discarded_calls() {
        let reference = |name: &str| CppFunctionReference {
            through_pointer: false,
            qualified: false,
            declaration_id: name.into(),
            name: name.into(),
            span: cleanup_span(),
        };
        let arguments = vec![CppCallArgument::Call {
            callee: reference("inner"),
            arguments: vec![],
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        }];
        let local = CppPlace {
            declaration_id: "captured".into(),
            name: "captured".into(),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let function = |name: &str, body, parameters| CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: name.into(),
            name: name.into(),
            path: vec![name.into()],
            function_kind: CppFunctionKind::Free,
            return_type: signed_integer(32, false),
            parameters,
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body,
        };
        for statement in [
            CppStatement::Declare {
                local: local.clone(),
                initializer: CppInitializer::Call {
                    callee: reference("outer"),
                    arguments: arguments.clone(),
                    conversions: vec![],
                    span: cleanup_span(),
                },
                span: cleanup_span(),
            },
            CppStatement::Call {
                callee: reference("outer"),
                arguments: arguments.clone(),
                span: cleanup_span(),
            },
        ] {
            let caller = function("caller", vec![statement], vec![]);
            let outer = function("outer", vec![], vec![local.clone()]);
            let mut inner = function("inner", vec![], vec![]);
            let validate = |inner: &CppFunction| {
                validate_reachable_calls(
                    "caller",
                    &BTreeMap::from([
                        ("caller".into(), &caller),
                        ("outer".into(), &outer),
                        ("inner".into(), inner),
                    ]),
                    &RecordIndex::default(),
                    CppExceptionBehavior::NormalOnly,
                    &mut Vec::new(),
                    &mut BTreeMap::new(),
                )
            };
            validate(&inner).unwrap();
            inner.return_type = signed_integer(64, false);
            assert!(validate(&inner).unwrap_err().contains("call result"));
            inner.return_type = signed_integer(32, false);
            inner.name = "forged".into();
            assert!(validate(&inner).unwrap_err().contains("is named"));
        }
        let constructor = CppInitializer::Constructor {
            callee: reference("ctor"),
            arguments,
            span: cleanup_span(),
        };
        assert!(
            constructor
                .validate_for_local(
                    &CppType::Record {
                        declaration_id: "R".into(),
                        name: "R".into(),
                        is_const: false
                    },
                    &ValidationPlaces::new(),
                    &RecordIndex::default(),
                    "fixture.cpp"
                )
                .unwrap_err()
                .contains("constructor arguments")
        );
    }

    #[test]
    fn return_call_artifacts_require_scalar_types_and_matching_returns() {
        let mut call = return_call();
        assert!(
            call.validate(
                &ValidationPlaces::new(),
                &RecordIndex::default(),
                "fixture.cpp"
            )
            .is_ok()
        );
        assert!(call.always_returns());
        assert!(validate_return_types(&[call.clone()], &signed_integer(64, false)).is_err());
        let CppStatement::ReturnCall {
            value_type,
            cleanups,
            ..
        } = &mut call
        else {
            unreachable!()
        };
        cleanups.clear();
        *value_type = CppType::Void;
        assert!(
            call.validate(
                &ValidationPlaces::new(),
                &RecordIndex::default(),
                "fixture.cpp"
            )
            .is_err()
        );
    }

    #[test]
    fn return_call_graphs_check_callee_identity_destination_arguments_and_cycles() {
        let function = |name: &str, body| CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: name.into(),
            name: name.into(),
            path: vec![name.into()],
            function_kind: CppFunctionKind::Free,
            return_type: signed_integer(32, false),
            parameters: vec![],
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body,
        };
        let caller = function("caller", vec![return_call()]);
        let callee = function("callee", vec![]);
        let validate = |caller: &CppFunction, callee: &CppFunction| {
            validate_reachable_calls(
                "caller",
                &BTreeMap::from([("caller".into(), caller), ("callee".into(), callee)]),
                &RecordIndex::default(),
                CppExceptionBehavior::NormalOnly,
                &mut Vec::new(),
                &mut BTreeMap::new(),
            )
        };
        assert!(validate(&caller, &callee).is_ok());
        let mut changed = callee.clone();
        changed.return_type = signed_integer(64, false);
        assert!(
            validate(&caller, &changed)
                .unwrap_err()
                .contains("call result")
        );
        changed = callee.clone();
        changed.return_type = CppType::Integer {
            bits: 32,
            signed: false,
            is_const: false,
            source_aliases: vec![],
        };
        assert!(
            validate(&caller, &changed)
                .unwrap_err()
                .contains("call result")
        );
        changed = callee.clone();
        changed.name = "other".into();
        assert!(
            validate(&caller, &changed)
                .unwrap_err()
                .contains("is named")
        );
        changed = callee.clone();
        changed.parameters.push(CppPlace {
            declaration_id: "parameter".into(),
            name: "parameter".into(),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        });
        assert!(
            validate(&caller, &changed)
                .unwrap_err()
                .contains("arguments")
        );
        let mut changed_caller = caller.clone();
        let CppStatement::ReturnCall {
            callee: reference, ..
        } = &mut changed_caller.body[0]
        else {
            unreachable!()
        };
        reference.declaration_id = "missing".into();
        assert!(
            validate(&changed_caller, &callee)
                .unwrap_err()
                .contains("missing reachable definition")
        );
        let CppStatement::ReturnCall {
            callee: reference, ..
        } = &mut changed_caller.body[0]
        else {
            unreachable!()
        };
        reference.declaration_id = "caller".into();
        reference.name = "caller".into();
        assert!(
            validate(&changed_caller, &callee)
                .unwrap_err()
                .contains("recursive C++ calls")
        );
    }

    #[test]
    fn method_receiver_constness_and_field_authority_are_checked_in_artifacts() {
        let record = CppRecord {
            byte_template_arguments: vec![],
            declaration_id: "record".into(),
            name: "State".into(),
            size_bytes: 8,
            alignment_bytes: 8,
            destructor: None,
            span: cleanup_span(),
            base: None,
            polymorphic: false,
            path: Vec::new(),
            fields: vec![CppField {
                declaration_id: "field".into(),
                name: "fee".into(),
                value_type: signed_integer(64, false),
                offset_bytes: 0,
                size_bytes: 8,
                span: cleanup_span(),
            }],
        };
        let records = RecordIndex::new(BTreeMap::from([("record".into(), &record)]));
        let mut receiver = CppPlace {
            declaration_id: "method@this".into(),
            name: "self".into(),
            value_type: CppType::LvalueReference {
                pointee: Box::new(CppType::Record {
                    declaration_id: "record".into(),
                    name: "State".into(),
                    is_const: false,
                }),
            },
            span: cleanup_span(),
        };
        let field = CppFieldReference {
            record_declaration_id: "record".into(),
            declaration_id: "field".into(),
            name: "fee".into(),
            span: cleanup_span(),
        };
        let object = CppPlaceReference {
            projections: Vec::new(),
            declaration_id: "method@this".into(),
            name: "self".into(),
            span: cleanup_span(),
        };
        let store = CppStatement::MemberStore {
            object: object.clone(),
            field: field.clone(),
            value: CppExpression::MemberLoad {
                object,
                field,
                value_type: signed_integer(64, false),
                span: cleanup_span(),
            },
            span: cleanup_span(),
        };
        let mut function = CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: "method".into(),
            name: "State_update".into(),
            path: vec!["State_update".into()],
            function_kind: CppFunctionKind::Method {
                record_declaration_id: "record".into(),
                record_name: "State".into(),
                is_const: false,
            },
            return_type: CppType::Void,
            parameters: vec![receiver.clone()],
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body: vec![store],
        };
        let sources = BTreeSet::from(["fixture.cpp".into()]);
        function
            .validate(
                "fixture.cpp",
                &sources,
                &records,
                false,
                CppExceptionBehavior::NormalOnly,
            )
            .unwrap();
        if let CppType::LvalueReference { pointee } = &mut receiver.value_type
            && let CppType::Record { is_const, .. } = pointee.as_mut()
        {
            *is_const = true;
        }
        function.parameters[0] = receiver;
        assert!(
            function
                .validate(
                    "fixture.cpp",
                    &sources,
                    &records,
                    false,
                    CppExceptionBehavior::NormalOnly
                )
                .unwrap_err()
                .contains("mismatched receiver")
        );
        if let CppFunctionKind::Method { is_const, .. } = &mut function.function_kind {
            *is_const = true;
        }
        assert!(
            function
                .validate(
                    "fixture.cpp",
                    &sources,
                    &records,
                    false,
                    CppExceptionBehavior::NormalOnly
                )
                .unwrap_err()
                .contains("const record reference")
        );

        let actual = function.parameters.clone();
        let arguments = vec![CppCallArgument::Reference {
            place: CppPlaceReference {
                projections: Vec::new(),
                declaration_id: "method@this".into(),
                name: "self".into(),
                span: cleanup_span(),
            },
        }];
        validate_call_arguments(
            &FunctionPlaces::new(&function).unwrap(),
            "read",
            &actual,
            &arguments,
            &RecordIndex::default(),
        )
        .unwrap();
        let mut writable = actual;
        if let CppType::LvalueReference { pointee } = &mut writable[0].value_type
            && let CppType::Record { is_const, .. } = pointee.as_mut()
        {
            *is_const = false;
        }
        assert!(
            validate_call_arguments(
                &FunctionPlaces::new(&function).unwrap(),
                "write",
                &writable,
                &arguments,
                &RecordIndex::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn compiler_constant_artifacts_reject_out_of_range_unsigned_values() {
        for (bits, value, valid) in [
            (32, "4294967295", true),
            (32, "4294967296", false),
            (64, "18446744073709551615", true),
            (64, "18446744073709551616", false),
            (64, "-1", false),
            (128, "340282366920938463463374607431768211455", true),
            (128, "340282366920938463463374607431768211456", false),
            (128, "-1", false),
        ] {
            let constant = CppExpression::CompilerConstant {
                value: value.into(),
                value_type: CppType::Integer {
                    bits,
                    signed: false,
                    is_const: false,
                    source_aliases: vec![],
                },
                span: cleanup_span(),
            };
            assert_eq!(
                constant
                    .validate(
                        &ValidationPlaces::new(),
                        &RecordIndex::default(),
                        "fixture.cpp"
                    )
                    .is_ok(),
                valid
            );
        }
    }

    #[test]
    fn wide_artifact_function_boundaries_require_matching_types() {
        let sources = BTreeSet::from(["fixture.cpp".into()]);
        let mut function = CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: "root".into(),
            name: "root".into(),
            path: vec!["root".into()],
            function_kind: CppFunctionKind::Free,
            return_type: signed_integer(64, false),
            parameters: vec![],
            declared_noexcept: true,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body: vec![CppStatement::Return {
                value: CppExpression::IntegerLiteral {
                    value: "1".into(),
                    value_type: signed_integer(64, false),
                    span: cleanup_span(),
                },
                cleanups: vec![],
                span: cleanup_span(),
            }],
        };
        let validate = |function: &CppFunction| {
            function.validate(
                "fixture.cpp",
                &sources,
                &RecordIndex::default(),
                false,
                CppExceptionBehavior::NormalOnly,
            )
        };
        validate(&function).unwrap();
        function.return_type = signed_integer(128, false);
        assert!(validate(&function).unwrap_err().contains("return"));
        function.return_type = signed_integer(64, false);
        function.parameters.push(CppPlace {
            declaration_id: "input".into(),
            name: "input".into(),
            value_type: signed_integer(128, false),
            span: cleanup_span(),
        });
        validate(&function).unwrap();
    }

    #[test]
    fn wide_artifacts_admit_only_supported_arithmetic_and_comparisons() {
        for signed in [false, true] {
            let ty = CppType::Integer {
                bits: 128,
                signed,
                is_const: false,
                source_aliases: vec![],
            };
            let literal = CppExpression::IntegerLiteral {
                value: "1".into(),
                value_type: ty.clone(),
                span: cleanup_span(),
            };
            for operator in [
                CppBinaryOperator::Add,
                CppBinaryOperator::Subtract,
                CppBinaryOperator::Multiply,
                CppBinaryOperator::Divide,
                CppBinaryOperator::Remainder,
                CppBinaryOperator::Equal,
                CppBinaryOperator::NotEqual,
                CppBinaryOperator::LessThan,
                CppBinaryOperator::GreaterThan,
                CppBinaryOperator::LessEqual,
                CppBinaryOperator::GreaterEqual,
            ] {
                let comparison = matches!(
                    operator,
                    CppBinaryOperator::Equal
                        | CppBinaryOperator::NotEqual
                        | CppBinaryOperator::LessThan
                        | CppBinaryOperator::GreaterThan
                        | CppBinaryOperator::LessEqual
                        | CppBinaryOperator::GreaterEqual
                );
                let expression = CppExpression::Binary {
                    operator,
                    left: Box::new(literal.clone()),
                    right: Box::new(literal.clone()),
                    value_type: if comparison {
                        CppType::Boolean {
                            bits: 8,
                            is_const: false,
                        }
                    } else {
                        ty.clone()
                    },
                    span: cleanup_span(),
                };
                assert_eq!(
                    expression
                        .validate(
                            &ValidationPlaces::new(),
                            &RecordIndex::default(),
                            "fixture.cpp"
                        )
                        .is_ok(),
                    matches!(
                        operator,
                        CppBinaryOperator::Divide | CppBinaryOperator::Remainder
                    ) || comparison
                        || (signed && operator == CppBinaryOperator::Multiply),
                    "{signed}: {operator:?}"
                );
            }
        }
    }

    #[test]
    fn wide_comparison_artifacts_require_matching_operands_and_boolean_results() {
        for signed in [false, true] {
            for operator in [
                CppBinaryOperator::Equal,
                CppBinaryOperator::NotEqual,
                CppBinaryOperator::LessThan,
                CppBinaryOperator::GreaterThan,
                CppBinaryOperator::LessEqual,
                CppBinaryOperator::GreaterEqual,
            ] {
                for (bits, operand_signed) in [(64, signed), (128, !signed)] {
                    let expression = CppExpression::Binary {
                        operator,
                        left: Box::new(CppExpression::IntegerLiteral {
                            value: "7".into(),
                            value_type: CppType::Integer {
                                bits: 128,
                                signed,
                                is_const: false,
                                source_aliases: vec![],
                            },
                            span: cleanup_span(),
                        }),
                        right: Box::new(CppExpression::IntegerLiteral {
                            value: "3".into(),
                            value_type: CppType::Integer {
                                bits,
                                signed: operand_signed,
                                is_const: false,
                                source_aliases: vec![],
                            },
                            span: cleanup_span(),
                        }),
                        value_type: CppType::Boolean {
                            bits: 8,
                            is_const: false,
                        },
                        span: cleanup_span(),
                    };
                    assert!(
                        expression
                            .validate(
                                &ValidationPlaces::new(),
                                &RecordIndex::default(),
                                "fixture.cpp"
                            )
                            .unwrap_err()
                            .contains("matching widths and signedness")
                    );
                }
                let literal = CppExpression::IntegerLiteral {
                    value: "7".into(),
                    value_type: signed_integer(128, false),
                    span: cleanup_span(),
                };
                let expression = CppExpression::Binary {
                    operator,
                    left: Box::new(literal.clone()),
                    right: Box::new(literal),
                    value_type: signed_integer(128, false),
                    span: cleanup_span(),
                };
                assert!(
                    expression
                        .validate(
                            &ValidationPlaces::new(),
                            &RecordIndex::default(),
                            "fixture.cpp"
                        )
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn wide_division_artifacts_require_compiler_resolved_operand_types() {
        for signed in [false, true] {
            for operator in [CppBinaryOperator::Divide, CppBinaryOperator::Remainder] {
                for (bits, operand_signed) in [(64, signed), (128, !signed)] {
                    let ty = CppType::Integer {
                        bits: 128,
                        signed,
                        is_const: false,
                        source_aliases: vec![],
                    };
                    let operand_ty = CppType::Integer {
                        bits,
                        signed: operand_signed,
                        is_const: false,
                        source_aliases: vec![],
                    };
                    let expression = CppExpression::Binary {
                        operator,
                        left: Box::new(CppExpression::IntegerLiteral {
                            value: "7".into(),
                            value_type: ty.clone(),
                            span: cleanup_span(),
                        }),
                        right: Box::new(CppExpression::IntegerLiteral {
                            value: "3".into(),
                            value_type: operand_ty,
                            span: cleanup_span(),
                        }),
                        value_type: ty,
                        span: cleanup_span(),
                    };
                    assert!(
                        expression
                            .validate(
                                &ValidationPlaces::new(),
                                &RecordIndex::default(),
                                "fixture.cpp"
                            )
                            .unwrap_err()
                            .contains("matching widths and signedness")
                    );
                }
            }
        }
    }

    #[test]
    fn signed_arithmetic_artifacts_reject_mixed_width_operands() {
        let literal = CppExpression::IntegerLiteral {
            value: "1".into(),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let cast = CppExpression::IntegralCast {
            value: Box::new(literal.clone()),
            value_type: signed_integer(64, false),
            span: cleanup_span(),
        };
        let mut expression = CppExpression::Binary {
            operator: CppBinaryOperator::Add,
            left: Box::new(cast.clone()),
            right: Box::new(cast),
            value_type: signed_integer(64, false),
            span: cleanup_span(),
        };
        for operator in [
            CppBinaryOperator::Add,
            CppBinaryOperator::Subtract,
            CppBinaryOperator::Multiply,
            CppBinaryOperator::Divide,
            CppBinaryOperator::Remainder,
        ] {
            if let CppExpression::Binary { operator: slot, .. } = &mut expression {
                *slot = operator;
            }
            expression
                .validate(
                    &ValidationPlaces::new(),
                    &RecordIndex::default(),
                    "fixture.cpp",
                )
                .unwrap();
        }
        if let CppExpression::Binary { right, .. } = &mut expression {
            **right = literal;
        }
        assert!(
            expression
                .validate(
                    &ValidationPlaces::new(),
                    &RecordIndex::default(),
                    "fixture.cpp"
                )
                .unwrap_err()
                .contains("matching widths and signedness")
        );
        if let CppExpression::Binary { right, .. } = &mut expression {
            let mut unsigned = signed_integer(64, false);
            if let CppType::Integer { signed, .. } = &mut unsigned {
                *signed = false;
            }
            **right = CppExpression::IntegerLiteral {
                value: "1".into(),
                value_type: unsigned,
                span: cleanup_span(),
            };
        }
        assert!(
            expression
                .validate(
                    &ValidationPlaces::new(),
                    &RecordIndex::default(),
                    "fixture.cpp"
                )
                .unwrap_err()
                .contains("matching widths and signedness")
        );
    }

    fn coin_constant() -> CppConstant {
        CppConstant {
            declaration_id: "coin".into(),
            name: "COIN".into(),
            value_type: signed_integer(64, true),
            initializer: CppExpression::IntegralCast {
                value: Box::new(CppExpression::IntegerLiteral {
                    value: "100000000".into(),
                    value_type: signed_integer(32, false),
                    span: cleanup_span(),
                }),
                value_type: signed_integer(64, true),
                span: cleanup_span(),
            },
            evaluated_value: "100000000".into(),
            span: cleanup_span(),
        }
    }

    fn max_money_constant(evaluated_value: &str) -> CppConstant {
        CppConstant {
            declaration_id: "max_money".into(),
            name: "MAX_MONEY".into(),
            value_type: signed_integer(64, true),
            initializer: CppExpression::Binary {
                operator: CppBinaryOperator::Multiply,
                left: Box::new(CppExpression::IntegralCast {
                    value: Box::new(CppExpression::IntegerLiteral {
                        value: "21000000".into(),
                        value_type: signed_integer(32, false),
                        span: cleanup_span(),
                    }),
                    value_type: signed_integer(64, false),
                    span: cleanup_span(),
                }),
                right: Box::new(CppExpression::ConstantReference {
                    constant: CppConstantReference {
                        declaration_id: "coin".into(),
                        name: "COIN".into(),
                        span: cleanup_span(),
                    },
                    value_type: signed_integer(64, false),
                    span: cleanup_span(),
                }),
                value_type: signed_integer(64, false),
                span: cleanup_span(),
            },
            evaluated_value: evaluated_value.into(),
            span: cleanup_span(),
        }
    }

    #[test]
    fn function_place_index_rejects_identity_reuse_across_lexical_scopes() {
        let place = |id: &str| CppPlace {
            declaration_id: id.into(),
            name: "same_spelling".into(),
            value_type: signed_integer(32, false),
            span: cleanup_span(),
        };
        let declaration = |id: &str| CppStatement::Declare {
            local: place(id),
            initializer: CppInitializer::Value {
                value: CppExpression::IntegerLiteral {
                    value: "0".into(),
                    value_type: signed_integer(32, false),
                    span: cleanup_span(),
                },
            },
            span: cleanup_span(),
        };
        let scope = |id: &str| CppStatement::Scope {
            body: vec![declaration(id)],
            cleanups: vec![],
            span: cleanup_span(),
        };
        let mut function = CppFunction {
            axiom: None,
            external: false,
            virtual_method: None,
            generic_instance: None,
            declaration_id: "root".into(),
            name: "root".into(),
            path: vec!["root".into()],
            function_kind: CppFunctionKind::Free,
            return_type: signed_integer(32, false),
            parameters: vec![place("parameter")],
            declared_noexcept: false,
            parameter_type_spellings: None,
            closure_captures: 0,
            span: cleanup_span(),
            body: vec![
                scope("first"),
                CppStatement::If {
                    condition: CppCondition::Expression(CppExpression::IntegerLiteral {
                        value: "1".into(),
                        value_type: signed_integer(32, false),
                        span: cleanup_span(),
                    }),
                    then_branch: vec![scope("then")],
                    else_branch: vec![scope("else")],
                    span: cleanup_span(),
                },
                CppStatement::TryCatchInt32 {
                    try_body: vec![scope("try")],
                    binding: place("catch"),
                    handler: vec![scope("handler")],
                    span: cleanup_span(),
                },
            ],
        };
        let places = FunctionPlaces::new(&function).unwrap();
        for id in [
            "parameter",
            "first",
            "then",
            "else",
            "try",
            "catch",
            "handler",
        ] {
            assert!(places.place_type(id).is_some(), "missing {id}");
        }
        assert_eq!(places.declarations.len(), 7);
        for id in [
            "first",
            "parameter",
            "catch",
            "then",
            "else",
            "try",
            "handler",
        ] {
            function.body.push(scope(id));
            let functions = BTreeMap::from([("root".into(), &function)]);
            let error = validate_reachable_calls(
                "root",
                &functions,
                &RecordIndex::default(),
                CppExceptionBehavior::NormalOnly,
                &mut Vec::new(),
                &mut BTreeMap::new(),
            )
            .unwrap_err();
            assert!(
                error.contains("duplicate C++ place declaration identity"),
                "{error}"
            );
            assert!(error.contains(id), "{error}");
            function.body.pop();
        }
    }

    #[test]
    fn schema_refuses_unknown_fields() {
        let input = br#"{"schema":1,"surprise":1}"#;
        let error = serde_json::from_slice::<CppExport>(input).unwrap_err();
        assert!(error.to_string().contains("unknown field"));
    }

    #[test]
    fn dependent_constant_requires_prior_identity_and_matching_checked_value() {
        let coin = coin_constant();
        let prior = BTreeMap::from([(coin.declaration_id.clone(), &coin)]);
        let sources = BTreeSet::from(["fixture.cpp".to_string()]);
        assert_eq!(
            max_money_constant("2100000000000000")
                .validate("fixture.cpp", &sources, &prior)
                .unwrap(),
            Some("coin".into())
        );

        let error = max_money_constant("2100000000000000")
            .validate("fixture.cpp", &sources, &BTreeMap::new())
            .unwrap_err();
        assert!(error.contains("unknown or later declaration"), "{error}");

        let error = max_money_constant("2099999999999999")
            .validate("fixture.cpp", &sources, &prior)
            .unwrap_err();
        assert!(
            error.contains("disagrees with its evaluated value"),
            "{error}"
        );
    }
    #[test]
    fn return_analysis_rejects_missing_return_in_the_reachable_constant_arm() {
        let condition = |value: &str| CppExpression::IntegralCast {
            value: Box::new(CppExpression::CompilerConstant {
                value: value.into(),
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            }),
            value_type: CppType::Boolean {
                bits: 8,
                is_const: false,
            },
            span: cleanup_span(),
        };
        let returned = CppStatement::Return {
            value: CppExpression::IntegerLiteral {
                value: "7".into(),
                value_type: signed_integer(32, false),
                span: cleanup_span(),
            },
            cleanups: vec![],
            span: cleanup_span(),
        };
        let branch = |condition: CppExpression, then_branch, else_branch| CppStatement::If {
            condition: condition.into(),
            then_branch,
            else_branch,
            span: cleanup_span(),
        };
        assert!(branch(condition("1"), vec![returned.clone()], vec![]).always_returns());
        assert!(!branch(condition("0"), vec![returned.clone()], vec![]).always_returns());
        assert!(branch(condition("0"), vec![], vec![returned.clone()]).always_returns());
        assert!(!branch(condition("1"), vec![], vec![returned.clone()]).always_returns());
        let unknown = CppExpression::Load {
            place: CppPlaceReference {
                projections: Vec::new(),
                declaration_id: "flag".into(),
                name: "flag".into(),
                span: cleanup_span(),
            },
            value_type: CppType::Boolean {
                bits: 8,
                is_const: false,
            },
            span: cleanup_span(),
        };
        assert!(!branch(unknown, vec![returned], vec![]).always_returns());
    }

    #[test]
    fn reference_loads_read_only_the_returned_referent() {
        let unsigned_char = |is_const| CppType::Integer {
            bits: 8,
            signed: false,
            is_const,
            source_aliases: Vec::new(),
        };
        let reference = |pointee| CppType::LvalueReference {
            pointee: Box::new(pointee),
        };
        let load = |cast_kind, explicit, source_type: CppType, value_type| CppScalarConversion {
            cast_kind,
            explicit,
            source_type,
            value_type,
            span: cleanup_span(),
        };
        let returned = reference(unsigned_char(true));
        load(
            CppScalarCastKind::ReferenceLoad,
            false,
            returned.clone(),
            unsigned_char(false),
        )
        .validate(&returned, "fixture.cpp")
        .unwrap();
        for (conversion, source) in [
            // An explicit cast is not an lvalue-to-rvalue conversion.
            (
                load(
                    CppScalarCastKind::ReferenceLoad,
                    true,
                    returned.clone(),
                    unsigned_char(false),
                ),
                returned.clone(),
            ),
            // The load yields the referent's own type.
            (
                load(
                    CppScalarCastKind::ReferenceLoad,
                    false,
                    returned.clone(),
                    signed_integer(32, false),
                ),
                returned.clone(),
            ),
            // Only a returned reference is loaded.
            (
                load(
                    CppScalarCastKind::ReferenceLoad,
                    false,
                    unsigned_char(false),
                    unsigned_char(false),
                ),
                unsigned_char(false),
            ),
            // Any other conversion of a reference must load it first.
            (
                load(
                    CppScalarCastKind::IntegralCast,
                    false,
                    returned.clone(),
                    signed_integer(32, false),
                ),
                returned.clone(),
            ),
            // A reference to an unsupported element is not loaded.
            (
                load(
                    CppScalarCastKind::ReferenceLoad,
                    false,
                    reference(signed_integer(64, false)),
                    signed_integer(64, false),
                ),
                reference(signed_integer(64, false)),
            ),
        ] {
            assert!(
                conversion.validate(&source, "fixture.cpp").is_err(),
                "{conversion:?}"
            );
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/languages/cpp/schema/tests.rs");
    }
}

#[cfg(test)]
mod frontend_identity_tests {
    use super::*;

    #[test]
    fn the_pinned_exporter_identity_is_accepted_and_others_are_named() {
        let profile = frontend_profile();
        let pinned = format!(
            "{}clang version {} (https://github.com/llvm/llvm-project)\n",
            expected_exporter_identity_prefix(),
            profile.clang_version
        );
        assert_eq!(check_exporter_identity(&pinned), Ok(()));
        for wrong in [
            pinned.replace(&format!("schema {}", profile.artifact_schema), "schema 1"),
            pinned.replace(
                &format!("click-cpp-exporter {}", profile.exporter_version),
                "click-cpp-exporter 0",
            ),
            pinned.replace(&profile.clang_version, "18.1.8"),
            String::new(),
        ] {
            let error = check_exporter_identity(&wrong).unwrap_err();
            assert!(error.contains("C++ exporter version mismatch"), "{error}");
            assert!(error.contains(&profile.clang_version), "{error}");
        }
    }
}
