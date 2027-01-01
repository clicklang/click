//! Contract-facing declarations shared by the C, C++ and Rust frontends.
//!
//! Source compatibility metadata is retained here. C source bodies and their
//! parsing/lowering extensions remain in the C frontend.

use super::c::syntax::CAbi;
use super::c::syntax::{
    CEnumDefinition, CExpression, CGlobal, CGlobalAggregate, CGlobalAggregateArray, CGlobalArray,
    CStatement, CStaticAggregate, CStaticAggregateArray, CStaticArray, CStaticLocal,
    CStringLiteral, CUnionLayout, DeclarationMap,
};
use super::c::target::{LongRank, PlainChar};
use crate::kernel::{BindingName, ProgramType};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

/// A C++ call whose receiver may be a derived object.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CppReceiverCall {
    pub method: String,
    pub dispatch: crate::kernel::CallDispatch,
    pub holder: Option<String>,
}

type LocalTypeMap = BTreeMap<BindingName, InterfaceType>;

/// C provides its declarations during parsing. For an imported executable
/// body the index is derived, and only a function whose locals are read
/// needs it. Clones share both the first traversal and the resulting map.
#[derive(Clone, Debug)]
pub(super) enum LocalTypes {
    Declared(Arc<LocalTypeMap>),
    FromBody(Arc<OnceLock<Arc<LocalTypeMap>>>),
}

impl From<LocalTypeMap> for LocalTypes {
    fn from(types: LocalTypeMap) -> Self {
        Self::Declared(Arc::new(types))
    }
}

impl PartialEq for LocalTypes {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Declared(left), Self::Declared(right)) => left == right,
            // ImportedFunction compares the prelowered bodies themselves.
            (Self::FromBody(_), Self::FromBody(_)) => true,
            _ => false,
        }
    }
}

impl Eq for LocalTypes {}

impl ImportedFunction {
    /// Whether two C functions have the same linkage name, signature and
    /// lowered body, so that a proof about one is a proof about the other.
    /// The declarations of the rest of their translation units, which each
    /// function carries, take no part, nor do source positions.
    pub fn same_c_definition(&self, other: &Self) -> bool {
        let own = |function: &Self| {
            Self {
                program_entry_state: None,
                callee_static_storage: Vec::new(),
                globals: Default::default(),
                global_arrays: Default::default(),
                global_aggregates: Default::default(),
                global_aggregate_arrays: Default::default(),
                storage_types: Default::default(),
                file_literals: Default::default(),
                ..function.clone()
            }
            .to_kernel_function()
        };
        self.return_type == other.return_type
            && self.return_pointee_constant == other.return_pointee_constant
            && self.parameters == other.parameters
            && own(self) == own(other)
    }
}

pub(super) struct ProgramStartup(
    crate::kernel::ExecutionState,
    crate::kernel::SurfaceEntryRoot,
);
impl PartialEq for ProgramStartup {
    fn eq(&self, rhs: &Self) -> bool {
        self.0 == rhs.0
    }
}
impl Eq for ProgramStartup {}
impl std::fmt::Debug for ProgramStartup {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportedFunction {
    pub(super) program_entry_state: Option<std::sync::Arc<ProgramStartup>>,
    /// Another thread may use this function's static storage
    /// (`ProgramFunction::with_shared_static_storage`).
    pub(super) shared_static_storage: bool,
    /// The static storage of the functions this one calls directly, beyond
    /// its own, which its entry installs (`ProgramFunction::callee_static_storage`).
    /// Set once the program's functions are all imported.
    pub(super) callee_static_storage: Vec<crate::kernel::ProgramFunction>,
    /// A typed language frontend may provide executable kernel semantics
    /// directly while reusing this declaration interface for Surface Click
    /// contract checking. C parsing always leaves this absent.
    pub(super) prelowered_kernel_function: Option<crate::kernel::ProgramFunction>,
    /// The pinned external constructor modeled by a throw in the prepared body.
    pub(super) opaque_exception_constructor: Option<&'static str>,
    pub(super) return_type: InterfaceType,
    pub(super) return_pointee_constant: bool,
    pub(super) return_reference: bool,
    /// A foreign opaque declaration can retain result construction without
    /// carrying an executable body. Ordinary C aggregate results use Copy.
    pub(super) aggregate_return_mode: crate::kernel::AggregateReturnMode,
    /// The C spelling used by a sidecar contract. Header-provided internal
    /// functions use a translation-unit-qualified kernel name in `name`.
    pub(super) source_name: String,
    pub(super) name: String,
    /// The frontend deliberately omitted a local definition at capture or import.
    pub(super) interface_only: bool,
    pub(super) inline_body: bool,
    /// Calls used as expression observers must have contracts with views only.
    pub(super) requires_read_only_contract: bool,
    /// The source promises that exceptions cannot escape this definition.
    /// Its checked contract must expose only normal outcomes.
    pub(super) requires_nonthrowing_contract: bool,
    /// The declaration names its parameters only by position, as a Rust
    /// `extern` block item does in Charon's output; the sidecar head names
    /// them ([`Self::named_by_head`]).
    pub(super) positional_parameters: bool,
    /// A closure's leading parameters that are the variables it captures. A
    /// sidecar names only the closure's own parameters; its contract reads
    /// the captures by name.
    pub(super) closure_captures: usize,
    /// The interface function a crate trait method's implementation
    /// implements, whose contract its own must refine.
    pub(super) trait_interface: Option<String>,
    /// Whether this is a C++ pure virtual method that overrides another.
    pub(super) pure_cpp_override: bool,
    /// Whether this is a C++ pure virtual method.
    pub(super) pure_virtual: bool,
    /// The generic function this declaration is an instance of, verified
    /// once for every type; the instance's contract is its contract at the
    /// declaration's types.
    pub(super) generic_instance: Option<String>,
    pub(super) rust_destructor: Option<super::rust::names::RustDestructor>,
    /// Whether a C++ call uses this method’s virtual interface.
    pub(super) cpp_virtual: bool,
    /// A C++ function's calls of methods on a receiver that may be an object
    /// of a derived class: the function called, and the reference parameter
    /// the receiver is, or `None` for `this`.
    pub(super) receiver_calls: Vec<CppReceiverCall>,
    pub(super) parameters: Vec<ImportedParameter>,
    pub(super) body: CStatement,
    /// Compiler-created carriers for statement-form callback calls. Keeping
    /// their origins explicit distinguishes them from user declarations with
    /// similar names and lets diagnostics name the written callback pointer.
    pub(super) callback_statement_sources:
        std::sync::Arc<BTreeMap<crate::kernel::BindingName, CExpression>>,
    /// Function-scope C label spellings resolved to kernel identities and
    /// executable statement indices after the complete body is parsed.
    pub(super) control_targets: BTreeMap<String, (crate::kernel::ControlTargetId, usize)>,
    pub(super) structs: DeclarationMap<RecordLayout>,
    /// Native frontends share their prepared nominal layouts across functions.
    /// Only indexed source queries read this; ordinary C declaration scopes stay local.
    pub(super) prepared_record_layouts: std::sync::Arc<BTreeMap<String, RecordLayout>>,
    /// Source paths shared by overloaded C++ declarations.
    pub(super) cpp_overload_paths: Option<std::sync::Arc<BTreeMap<String, String>>>,
    /// Clang's identity for the C++ function, which names the source file of
    /// one with internal linkage.
    pub(super) cpp_declaration: Option<std::sync::Arc<str>>,
    /// The linker symbol of an externally visible C++ project function, which
    /// its declaration identity does not always determine.
    pub(super) cpp_link_symbol: Option<std::sync::Arc<str>>,
    pub(super) cpp_source_signature: Option<std::sync::Arc<str>>,
    pub(super) enums: DeclarationMap<CEnumDefinition>,
    pub(super) unions: DeclarationMap<CUnionLayout>,
    pub(super) globals: DeclarationMap<CGlobal>,
    pub(super) global_arrays: DeclarationMap<CGlobalArray>,
    pub(super) global_aggregates: DeclarationMap<CGlobalAggregate>,
    pub(super) global_aggregate_arrays: DeclarationMap<CGlobalAggregateArray>,
    pub(super) static_locals: BTreeMap<crate::kernel::BindingName, CStaticLocal>,
    pub(super) static_arrays: BTreeMap<crate::kernel::BindingName, CStaticArray>,
    /// The declared types of the global and static objects above, by every
    /// name a clause uses for them, rebuilt whenever they change.
    pub(super) storage_types: std::sync::Arc<StorageTypes>,
    pub(super) static_aggregates: BTreeMap<crate::kernel::BindingName, CStaticAggregate>,
    pub(super) static_aggregate_arrays: BTreeMap<crate::kernel::BindingName, CStaticAggregateArray>,
    /// The actual type of each automatic declaration, keyed by binding
    /// identity. Name lookup for sidecars preserves lexical scope.
    pub(super) local_types: LocalTypes,
    /// The automatic locals of reference type, by the name the source gives
    /// each. Its carrying pointer has a typed reference-carrier binding.
    pub(super) local_references: BTreeSet<crate::kernel::BindingName>,
    pub(super) file_literals: std::sync::Arc<[CStringLiteral]>,
    pub(super) string_literals: Vec<CStringLiteral>,
    /// For a Rust function, the iterator each loop advances, by loop index
    /// (the loops in preorder): the state a proof names `iter` in that loop
    /// and `loop(i).iter` elsewhere.
    pub(super) loop_iterators: Vec<Option<RustLoopIterator>>,
    /// For a C function, the declarations visible at the end of its body,
    /// before its closing brace: the scope of a proof clause after its last
    /// statement, where no statement's site gives one.
    pub(super) body_end_scope: Option<crate::languages::c::syntax::CSourceBindings>,
    /// For a C function, the declarations visible before its body opens:
    /// its parameters, the C names a clause about a returned outcome is
    /// written in, since the body's locals have left scope.
    pub(super) parameter_scope: Option<crate::languages::c::syntax::CSourceBindings>,
    pub(super) source_sites: Option<std::sync::Arc<SourceSites>>,
}

/// The statements as written of a function whose front end lowers its own
/// body, and the one each region of that body comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSites {
    /// Each statement's path, `statement(i).statement(j)...`, by its index.
    pub paths: Vec<Vec<u32>>,
    /// The statement each region comes from, by region in the order the
    /// source layout numbers them; `None` for a region the lowering added.
    pub regions: Vec<Option<u32>>,
    pub object_bindings: Vec<ObjectBindingRegions>,
    /// The statement each declaration the lowering places at a source
    /// statement comes from, by the declaration's binding.
    pub declarations: Vec<(crate::kernel::BindingName, u32)>,
}

/// The source layout's regions for a coercion of one written call argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObjectBindingRegions {
    pub argument: Option<usize>,
    pub binding: crate::kernel::RustBindingContract,
    pub call: usize,
    pub acquire: usize,
    pub release: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportedParameter {
    pub(super) interface_type: InterfaceType,
    pub(super) name: crate::kernel::BindingName,
    pub(super) volatile: bool,
    pub(super) pointee_volatile: bool,
    pub(super) constant: bool,
    pub(super) pointee_constant: bool,
    /// Whether the source declares a reference, as C++ `int&` does. The
    /// parameter's type is the pointer that carries it.
    pub(super) reference: bool,
    pub(super) fixed_reference_bounds: Option<crate::kernel::LayoutSize>,
    /// The layout of a record value or an immediate record pointee.
    /// The declared type determines which case applies.
    pub(super) struct_layout: Option<RecordLayout>,
}

/// An interned source type and its canonical kernel projection.
pub type InterfaceTypeId = crate::TypeId<InterfaceType, crate::TypeId<crate::kernel::ProgramType>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum InterfaceType {
    /// Plain char is distinct from both `signed char` and `unsigned char` in
    /// C compatibility. Its signedness is the target's, fixed when the source
    /// is parsed: unsigned for the Linux kernel target, signed for x86-64
    /// user space. Its values and kernel representation are those of
    /// [`PlainChar::byte_type`].
    Char(PlainChar),
    /// A value of an abstract type parameter, as in a generic Rust trait's
    /// interface; its kernel type is `ProgramType::Parameter`.
    Parameter(crate::kernel::TypeParameterName),
    Void,
    Bool,
    Int8,
    Int16,
    Int32,
    UInt8,
    UInt16,
    UInt32,
    /// Source compatibility retains the rank even under a pointer or array.
    Int64(LongRank),
    UInt64(LongRank),
    /// Kernel wide scalars; source parsing/admission remains unsupported.
    Int128,
    UInt128,
    Float32,
    Float64,
    /// A declared tag, including incomplete and recursive records.
    Struct(crate::NominalId),
    Union(crate::NominalId),
    /// A child type is canonical, so a pointer or array occupies one
    /// fixed-size node regardless of the depth of the declarator.
    Pointer(InterfaceTypeId),
    Array(InterfaceTypeId, u32),
    /// The target of Click's untyped `Pointer`. Unlike C `void`, this
    /// never confers C conversion rules or a byte view.
    Opaque,
    /// A function designator. Only its address is a first-class value.
    Function(Option<crate::TypeId<CallbackInterface>>),
    /// Unsized pointees. A pointer to either carries an element count.
    /// Keeping `str` distinct from `[u8]` preserves the UTF-8 invariant.
    Slice(InterfaceTypeId),
    Str,
}

/// A callback parameter retains source rank and pointee qualification.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct CallbackParameter {
    pub(super) interface_type: InterfaceType,
    pub(super) pointee_constant: bool,
}

/// The source signature, including qualifiers, before ABI projection.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct CallbackInterface {
    pub(super) return_type: InterfaceType,
    pub(super) return_pointee_constant: bool,
    pub(super) parameters: Vec<CallbackParameter>,
    exceptional: crate::kernel::ExceptionalSignature,
}

/// How the same declaration is represented inside a logical value. Field
/// order belongs to the constructor and can differ from physical offsets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordProduct {
    pub value_type: crate::kernel::TypeParameterName,
    pub variant: String,
    pub fields: Arc<[String]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordLayout {
    pub(super) product: Option<Arc<RecordProduct>>,
    /// A Rust record whose compiler-generated destructor has its own
    /// resource contract (for example a recursive linked list).
    pub(super) rust_drop_glue: bool,
    /// A definition is attached to its declaration, so recursive fields
    /// and addresses of materialized copies retain the same identity.
    pub(super) record: Option<InterfaceType>,
    pub(super) bit_field_bytes: Option<crate::kernel::BitFieldBytes>,
    pub(super) fields: BTreeMap<String, RecordField>,
    /// Top-level fields in layout order, including any zero-sized fields
    /// that share an offset. The field itself holds the nominal type.
    pub(super) fields_by_offset: Vec<(crate::kernel::LayoutOffset, String)>,
    /// Leaf fields used when a struct value is copied through the kernel.
    /// Embedded struct fields are flattened here while preserving their
    /// declared names as qualified paths and their complete ABI offsets.
    pub(super) aggregate_fields: Vec<RecordScalarField>,
    /// Address-overlapping union storage retained separately from scalar leaf
    /// fields. Flattening union members into `aggregate_fields` would make a
    /// by-value copy overwrite one member with another.
    pub(super) aggregate_unions: Vec<RecordUnionLayout>,
    /// A number, or for a symbolic layout, an instance of a generic struct
    /// at an abstract type, its `sizeof` term.
    pub(super) size: crate::kernel::LayoutSize,
    pub(super) alignment_bytes: u32,
    /// The struct's strict-aliasing class (`design/effective-types.md`),
    /// for a struct the C parser declared.
    pub(super) class: Option<crate::kernel::effective_type::CStructClass>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordField {
    pub(super) interface_type: InterfaceType,
    pub(super) long_double: bool,
    pub(super) pointee_constant: bool,
    pub(super) enum_name: Option<String>,
    /// A number, or in a symbolic layout the field's `offsetof` term.
    pub(super) offset: crate::kernel::LayoutOffset,
    /// The field's width; 0 for a value of an abstract type, whose extent is
    /// `sizeof(T)` ([`RecordField::extent`]).
    pub(super) byte_width: u32,
    /// Rust source type when the direct program value alone does not
    /// determine ownership, for example a box carried as a pointer.
    pub(super) rust_type: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RecordScalarField {
    pub(super) pointee_constant: bool,
    pub(super) name: String,
    pub(super) offset: crate::kernel::LayoutOffset,
    pub(super) interface_type: InterfaceType,
}

impl RecordScalarField {
    /// The leaf's byte offset in a concrete layout.
    pub(super) fn offset_bytes(&self) -> u32 {
        self.offset.concrete()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RecordUnionField {
    pub(super) name: String,
    pub(super) offset_bytes: u32,
    pub(super) interface_type: InterfaceType,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct RecordUnionLayout {
    pub(super) name: String,
    pub(super) offset_bytes: u32,
    pub(super) size_bytes: u32,
    pub(super) fields: Vec<RecordUnionField>,
}

impl CallbackParameter {
    pub fn pointee_is_constant(&self) -> bool {
        self.pointee_constant
    }

    pub fn new(interface_type: InterfaceType, pointee_constant: bool) -> Self {
        Self {
            interface_type,
            pointee_constant,
        }
    }

    pub fn interface_type(&self) -> InterfaceType {
        self.interface_type
    }

    pub fn struct_name(&self) -> Option<&str> {
        self.interface_type.base_type().struct_name()
    }
}

impl crate::types::Component for CallbackInterface {
    type Projection = ();
    fn project(&self) {}
    fn table() -> &'static crate::types::TypeTable<Self> {
        static SIGNATURES: std::sync::LazyLock<crate::types::TypeTable<CallbackInterface>> =
            std::sync::LazyLock::new(crate::types::TypeTable::new);
        &SIGNATURES
    }
}

impl CallbackInterface {
    fn intern(self) -> crate::TypeId<Self> {
        crate::TypeId::of(self)
    }

    pub fn pointer_type(&self) -> InterfaceType {
        InterfaceType::Function(Some(self.clone().intern())).ptr()
    }

    pub fn kernel_signature(&self) -> crate::kernel::CallbackSignature {
        crate::kernel::CallbackSignature::new(
            (
                self.return_type.to_kernel_type(),
                self.return_pointee_constant,
            ),
            &self
                .parameters
                .iter()
                .map(|p| (p.interface_type.to_kernel_type(), p.pointee_constant))
                .collect::<Vec<_>>(),
            self.exceptional,
        )
        .unwrap_or(crate::kernel::CallbackSignature::UNSPECIFIED)
    }

    fn from_kernel_signature(
        signature: crate::kernel::CallbackSignature,
    ) -> Option<crate::TypeId<Self>> {
        let declaration = signature.parts()?;
        Some(
            Self {
                return_type: declaration.result.0.into(),
                return_pointee_constant: declaration.result.1,
                parameters: declaration
                    .parameters
                    .iter()
                    .map(|&(ty, constant)| CallbackParameter::new(ty.into(), constant))
                    .collect(),
                exceptional: declaration.exceptional,
            }
            .intern(),
        )
    }
    pub fn new(
        return_type: InterfaceType,
        parameters: Vec<CallbackParameter>,
        return_pointee_constant: bool,
    ) -> Self {
        Self {
            return_type,
            parameters,
            return_pointee_constant,
            exceptional: crate::kernel::ExceptionalSignature::None,
        }
    }

    pub fn return_type(&self) -> InterfaceType {
        self.return_type
    }

    pub fn return_struct_name(&self) -> Option<&str> {
        self.return_type.base_type().struct_name()
    }

    pub fn parameters(&self) -> &[CallbackParameter] {
        &self.parameters
    }
}

impl InterfaceType {
    /// A logical field with a nominal record pointer retains its class.
    /// Use the same type for a program constructor and its specification.
    pub fn pointer_object_class(self) -> Option<crate::kernel::effective_type::CAccessClass> {
        let pointee = self.pointee()?;
        pointee.base_type().struct_name()?;
        pointee.access_class()
    }

    pub fn algebraic_value_type(self) -> crate::kernel::AlgebraicValueType {
        use crate::kernel::AlgebraicValueType;
        match self.pointer_object_class() {
            Some(class) => AlgebraicValueType::ObjectPointer(self.to_kernel_type(), class),
            None => AlgebraicValueType::Program(self.to_kernel_type()),
        }
    }

    /// The type as C spells it, `unsigned long *` or `char [8]`, for a
    /// diagnostic about a C or C++ declaration. `long` and `long long` keep
    /// their rank, which can be what differs. A type C has no spelling for,
    /// a Click `Pointer` or a Rust slice or type parameter, is spelled as
    /// Click spells it.
    pub fn c_spelling(self) -> String {
        let mut ty = self;
        let mut suffix = crate::types::Declarator::default();
        loop {
            let base = match ty {
                Self::Pointer(target) => {
                    ty = target.get();
                    if matches!(
                        ty,
                        Self::Opaque
                            | Self::Parameter(_)
                            | Self::Function(None)
                            | Self::Slice(_)
                            | Self::Str
                    ) {
                        return format!(
                            "{}{}",
                            crate::kernel::program_type_spelling(ty.ptr().to_kernel_type()),
                            suffix
                        );
                    }
                    suffix.pointer();
                    continue;
                }
                Self::Array(element, length) => {
                    ty = element.get();
                    suffix.array(length);
                    continue;
                }
                Self::Function(Some(signature)) => {
                    let signature = signature.value();
                    return suffix.function(
                        (
                            signature.return_type.c_spelling(),
                            signature.return_pointee_constant,
                        ),
                        signature
                            .parameters
                            .iter()
                            .map(|p| (p.interface_type.c_spelling(), p.pointee_constant)),
                        None,
                    );
                }
                Self::Char(_) => "char",
                Self::Void => "void",
                Self::Bool => "_Bool",
                Self::Int8 => "signed char",
                Self::UInt8 => "unsigned char",
                Self::Int16 => "short",
                Self::UInt16 => "unsigned short",
                Self::Int32 => "int",
                Self::UInt32 => "unsigned int",
                Self::Int64(rank) => rank.signed_spelling(),
                Self::UInt64(rank) => rank.unsigned_spelling(),
                Self::Int128 => "__int128",
                Self::UInt128 => "unsigned __int128",
                Self::Float32 => "float",
                Self::Float64 => "double",
                _ => crate::kernel::program_type_spelling(ty.to_kernel_type()),
            };
            return if suffix.is_empty() {
                base.into()
            } else {
                format!("{base} {suffix}")
            };
        }
    }

    pub fn abi_size_bytes(self) -> u32 {
        CAbi::SUPPORTED.size_and_alignment(self).0
    }

    /// The type's alignment in the supported ABI.
    pub fn abi_alignment_bytes(self) -> u32 {
        CAbi::SUPPORTED.size_and_alignment(self).1
    }

    /// The same type with any `long long` rank replaced by `long`. Use it
    /// wherever only representation matters: arithmetic, value conversion,
    /// and matching a Click specification type (`int64`, `uint64`) against
    /// a C type of either rank.
    pub fn erase_long_rank(self) -> Self {
        self.map_leaf(|leaf| match leaf {
            Self::Int64(_) => Self::Int64(LongRank::Long),
            Self::UInt64(_) => Self::UInt64(LongRank::Long),
            other => other,
        })
    }

    /// The `long`/`long long` rank of a 64-bit integer type or of the
    /// element type of its pointer, pointer-pointer, or array forms.
    pub fn long_rank(mut self) -> Option<LongRank> {
        while let Self::Pointer(t) | Self::Array(t, _) | Self::Slice(t) = self {
            self = t.get();
        }
        match self {
            Self::Int64(rank) | Self::UInt64(rank) => Some(rank),
            _ => None,
        }
    }
}

/// The declared types of the global and static objects a function sees,
/// by each name a clause may use for one: its source spelling and its kernel
/// name. A static's spelling hides a global's, and a spelling two statics
/// share names the later one in kernel-name order, as the kernel binds them
/// in that order and its later binding of a spelling wins.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct StorageTypes {
    declarations: BTreeMap<BindingName, StorageDeclaration>,
}

/// An external array declaration can lack its outer bound until linking.
/// Preserve its element type without manufacturing a length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageDeclaration {
    Complete(ProgramType),
    IncompleteArray(ProgramType),
}

impl From<&CGlobalArray> for StorageDeclaration {
    fn from(array: &CGlobalArray) -> Self {
        match array.complete_c_type() {
            Some(ty) => Self::Complete(ty.to_kernel_type()),
            None => Self::IncompleteArray(array.row_type().to_kernel_type()),
        }
    }
}

impl From<&CGlobalAggregate> for StorageDeclaration {
    fn from(record: &CGlobalAggregate) -> Self {
        Self::Complete(ProgramType::struct_type(record.struct_name()))
    }
}

impl From<&CGlobalAggregateArray> for StorageDeclaration {
    fn from(array: &CGlobalAggregateArray) -> Self {
        match array.complete_c_type() {
            Some(ty) => Self::Complete(ty.to_kernel_type()),
            None => Self::IncompleteArray(ProgramType::struct_type(array.struct_name())),
        }
    }
}

impl StorageDeclaration {
    /// The record stored inline, possibly as an array element. An array
    /// of pointers to records holds pointer cells.
    pub fn struct_name(self) -> Option<&'static str> {
        match self {
            Self::Complete(ty) | Self::IncompleteArray(ty) => {
                ty.without_array_bounds().struct_name()
            }
        }
    }

    pub fn array_element_type(self) -> Option<ProgramType> {
        match self {
            Self::Complete(ty) => ty.array_element_type(),
            Self::IncompleteArray(row) => Some(row),
        }
    }

    /// Dimensions used to linearize an indexing expression. The outer
    /// bound is not part of any stride. It may be absent before linking.
    /// A complete object retains its outer bound. An incomplete declaration
    /// still specifies the row its decayed pointer addresses.
    pub fn index_type(self) -> Option<ProgramType> {
        match self {
            Self::Complete(ty @ ProgramType::Array(..)) => Some(ty),
            Self::IncompleteArray(row @ ProgramType::Array(..)) => Some(row.ptr()),
            _ => None,
        }
    }
}

impl StorageTypes {
    pub(super) fn of(
        globals: &DeclarationMap<CGlobal>,
        global_arrays: &DeclarationMap<CGlobalArray>,
        static_locals: &BTreeMap<crate::kernel::BindingName, CStaticLocal>,
        static_arrays: &BTreeMap<crate::kernel::BindingName, CStaticArray>,
        aggregates: StorageAggregates<'_>,
    ) -> Self {
        use StorageDeclaration::Complete;
        let mut types = Self::default();
        // A static hides a file-scope object of its spelling only inside its
        // own scope. A contract is read outside the body, so the file-scope
        // objects come last and keep their spellings. Of several statics, a
        // contract names the first, as the frame at entry does.
        let mut bind = |spelling: &str, name: &BindingName, ty| {
            types.declarations.insert(name.clone(), ty);
            types.declarations.entry(spelling.into()).or_insert(ty);
        };
        for local in static_locals.values() {
            bind(
                local.name(),
                local.kernel_name(),
                Complete(local.interface_type().to_kernel_type()),
            );
        }
        for array in static_arrays.values() {
            bind(
                array.name(),
                array.kernel_name(),
                Complete(array.interface_type().to_kernel_type()),
            );
        }
        for record in aggregates.statics.values() {
            bind(
                record.name(),
                record.kernel_name(),
                Complete(ProgramType::struct_type(record.struct_name())),
            );
        }
        for array in aggregates.static_arrays.values() {
            bind(
                array.name(),
                array.kernel_name(),
                Complete(array.interface_type().to_kernel_type()),
            );
        }
        let mut bind = |spelling: &str, name: &BindingName, ty| {
            types.declarations.insert(name.clone(), ty);
            types.declarations.insert(spelling.into(), ty);
        };
        for (spelling, global) in globals {
            bind(
                spelling,
                global.kernel_name(),
                Complete(global.interface_type().to_kernel_type()),
            );
        }
        for (spelling, array) in global_arrays {
            bind(spelling, array.kernel_name(), array.into());
        }
        for (spelling, record) in aggregates.globals {
            bind(spelling, record.kernel_name(), record.into());
        }
        for (spelling, array) in aggregates.global_arrays {
            bind(spelling, array.kernel_name(), array.into());
        }
        types
    }
}

/// The records and record arrays in the function's declaration environment.
pub(super) struct StorageAggregates<'a> {
    pub(super) globals: &'a DeclarationMap<CGlobalAggregate>,
    pub(super) global_arrays: &'a DeclarationMap<CGlobalAggregateArray>,
    pub(super) statics: &'a BTreeMap<crate::kernel::BindingName, CStaticAggregate>,
    pub(super) static_arrays: &'a BTreeMap<crate::kernel::BindingName, CStaticAggregateArray>,
}

/// The global and static objects a function sees, with the types its front
/// end declared for them. Shared, so a copy costs nothing.
#[derive(Clone)]
pub struct GlobalDeclarations(std::sync::Arc<StorageTypes>);

impl GlobalDeclarations {
    /// Address-backed declarations visible under source spellings. The
    /// parser uses these same declarations for layout and array strides.
    pub fn named_aggregates(&self) -> impl Iterator<Item = (String, StorageDeclaration)> + '_ {
        self.0
            .declarations
            .iter()
            .filter_map(|(name, &declaration)| {
                if let StorageDeclaration::Complete(ty) = declaration
                    && !ty.is_aggregate()
                {
                    return None;
                }
                Some((name.named()?.to_owned(), declaration))
            })
    }

    /// Every declaration visible under a source spelling.
    pub fn named_declarations(&self) -> impl Iterator<Item = (&str, StorageDeclaration)> + '_ {
        self.0
            .declarations
            .iter()
            .filter_map(|(name, &declaration)| Some((name.named()?, declaration)))
    }

    /// The `_Bool` objects visible under source spellings.
    pub fn boolean_names(&self) -> impl Iterator<Item = String> + '_ {
        (self.0.declarations.iter()).filter_map(|(name, declaration)| {
            let boolean = matches!(declaration, StorageDeclaration::Complete(ProgramType::Bool));
            boolean.then(|| name.named().map(str::to_owned))?
        })
    }

    /// Mirrors a scalar GlobalObject binding in the execution state.
    pub fn object_type(&self, name: &BindingName) -> Option<ProgramType> {
        match *self.0.declarations.get(name)? {
            StorageDeclaration::Complete(ty) if !ty.is_aggregate() => Some(ty),
            _ => None,
        }
    }

    /// Mirrors an ArrayObject binding, including arrays of nominal records.
    pub fn array_element_type(&self, name: &BindingName) -> Option<ProgramType> {
        self.0.declarations.get(name)?.array_element_type()
    }

    pub fn record_type(&self, name: &BindingName) -> Option<ProgramType> {
        match *self.0.declarations.get(name)? {
            StorageDeclaration::Complete(
                record @ (ProgramType::Struct(_) | ProgramType::Union(_)),
            ) => Some(record),
            _ => None,
        }
    }
    pub fn declares(&self, name: &BindingName) -> bool {
        self.0.declarations.contains_key(name)
    }
}

#[derive(Clone, Default)]
pub struct LinkedGlobals {
    globals: DeclarationMap<CGlobal>,
    arrays: DeclarationMap<CGlobalArray>,
    aggregates: DeclarationMap<CGlobalAggregate>,
    aggregate_arrays: DeclarationMap<CGlobalAggregateArray>,
}

impl LinkedGlobals {
    pub fn of<'a>(definitions: impl IntoIterator<Item = &'a ImportedFunction>) -> Self {
        fn collect<T: Clone>(
            linked: &mut DeclarationMap<T>,
            declarations: &DeclarationMap<T>,
            is_static: fn(&T) -> bool,
        ) {
            for (name, object) in declarations {
                if !is_static(object) && !linked.contains_key(name) {
                    linked.insert(name.clone(), object.clone());
                }
            }
        }
        let mut linked = Self::default();
        for definition in definitions {
            collect(
                &mut linked.globals,
                &definition.globals,
                CGlobal::is_file_static,
            );
            collect(
                &mut linked.arrays,
                &definition.global_arrays,
                CGlobalArray::is_file_static,
            );
            collect(
                &mut linked.aggregates,
                &definition.global_aggregates,
                CGlobalAggregate::is_file_static,
            );
            collect(
                &mut linked.aggregate_arrays,
                &definition.global_aggregate_arrays,
                CGlobalAggregateArray::is_file_static,
            );
        }
        linked
    }
}

impl ImportedFunction {
    pub fn program_entry_state(&self) -> Option<&crate::kernel::ExecutionState> {
        self.program_entry_state.as_ref().map(|e| &e.0)
    }
    pub fn program_entry_root(&self) -> Option<&crate::kernel::SurfaceEntryRoot> {
        self.program_entry_state.as_ref().map(|e| &e.1)
    }

    /// Install only the state computed by the kernel from the linked definitions.
    pub fn initialize_program_storage(
        &mut self,
        functions: Vec<crate::kernel::ProgramFunction>,
    ) -> Option<()> {
        let (state, root) = crate::kernel::initialize_registered_program_storage(functions)?;
        self.program_entry_state = Some(std::sync::Arc::new(ProgramStartup(state, root)));
        Some(())
    }

    /// Mark the static storage of a program that may start threads.
    pub fn with_shared_static_storage(mut self, shared: bool) -> Self {
        self.shared_static_storage = shared;
        self
    }

    pub fn set_callee_static_storage(&mut self, storage: Vec<crate::kernel::ProgramFunction>) {
        self.callee_static_storage = storage;
    }

    pub fn callee_static_storage(&self) -> &[crate::kernel::ProgramFunction] {
        &self.callee_static_storage
    }

    pub fn opaque_exception_constructor(&self) -> Option<&'static str> {
        self.opaque_exception_constructor
    }

    pub fn is_interface_only(&self) -> bool {
        self.interface_only
    }

    pub fn rust_destructor(&self) -> Option<&super::rust::names::RustDestructor> {
        self.rust_destructor.as_ref()
    }

    pub fn cpp_source_signature(&self) -> Option<&str> {
        self.cpp_source_signature.as_deref()
    }

    /// The global and static objects this function sees, as declared.
    pub fn global_declarations(&self) -> GlobalDeclarations {
        GlobalDeclarations(self.storage_types.clone())
    }

    /// This function seeing `globals`, the program's globals with external
    /// linkage ([`LinkedGlobals::of`]): the objects a bodiless function's
    /// contract can name.
    pub fn with_linked_globals(self, globals: &LinkedGlobals) -> Self {
        self.with_global_storage(
            globals.globals.clone(),
            globals.arrays.clone(),
            globals.aggregates.clone(),
            globals.aggregate_arrays.clone(),
        )
    }

    /// Rebuild `storage_types` after the objects it indexes change.
    fn index_storage_types(mut self) -> Self {
        self.storage_types = std::sync::Arc::new(StorageTypes::of(
            &self.globals,
            &self.global_arrays,
            &self.static_locals,
            &self.static_arrays,
            StorageAggregates {
                globals: &self.global_aggregates,
                global_arrays: &self.global_aggregate_arrays,
                statics: &self.static_aggregates,
                static_arrays: &self.static_aggregate_arrays,
            },
        ));
        self
    }
}

impl ImportedFunction {
    /// Retain field names for proof synthesis on nominal pointer parameters.
    pub fn with_parameter_pointee_layouts(
        mut self,
        layouts: &BTreeMap<String, RecordLayout>,
    ) -> Self {
        for parameter in &mut self.parameters {
            if parameter.interface_type.is_thin_pointer()
                && let Some(layout) = parameter
                    .interface_type
                    .pointee()
                    .and_then(InterfaceType::struct_name)
                    .and_then(|name| layouts.get(name))
            {
                parameter.struct_layout = Some(layout.clone());
            }
        }
        self
    }

    /// An explicitly declared one-call proof, represented with ordinary C AST nodes.
    pub fn with_proof_body(mut self, body: CStatement) -> Self {
        self.body = body;
        self
    }

    /// This function with `storage` as its callees' static storage, for a
    /// function synthesized after import.
    pub fn with_callee_static_storage(
        mut self,
        storage: Vec<crate::kernel::ProgramFunction>,
    ) -> Self {
        self.set_callee_static_storage(storage);
        self
    }

    pub fn with_return_pointee_constant(mut self, constant: bool) -> Self {
        self.return_pointee_constant = constant;
        self
    }

    pub fn with_return_reference(mut self, reference: bool) -> Self {
        self.return_reference = reference;
        self
    }

    pub(crate) fn with_nonthrowing_contract(mut self, required: bool) -> Self {
        self.requires_nonthrowing_contract = required;
        self
    }

    pub fn requires_nonthrowing_contract(&self) -> bool {
        self.requires_nonthrowing_contract
    }

    pub(crate) fn with_read_only_contract(mut self, required: bool) -> Self {
        self.requires_read_only_contract = required;
        self
    }

    /// A declaration whose parameters are known only by position.
    pub(crate) fn with_positional_parameters(mut self) -> Self {
        self.positional_parameters = true;
        self
    }

    /// A crate trait method's implementation of `interface`.
    pub(crate) fn with_trait_interface(mut self, interface: Option<String>) -> Self {
        self.trait_interface = interface;
        self
    }

    pub(crate) fn with_pure_cpp_override(mut self, pure: bool) -> Self {
        self.pure_cpp_override = pure;
        self
    }

    /// Whether this is a C++ pure virtual method that overrides another.
    pub fn is_pure_cpp_override(&self) -> bool {
        self.pure_cpp_override
    }

    pub(crate) fn with_pure_virtual(mut self, pure: bool) -> Self {
        self.pure_virtual = pure;
        self
    }

    /// Whether this is a C++ pure virtual method, which has no body.
    pub fn is_pure_virtual(&self) -> bool {
        self.pure_virtual
    }

    /// The interface function this function implements, when it is a crate
    /// trait method's implementation.
    pub fn trait_interface(&self) -> Option<&str> {
        self.trait_interface.as_deref()
    }

    /// An instance of the generic function `generic`.
    pub fn with_generic_instance(mut self, generic: Option<String>) -> Self {
        self.generic_instance = generic;
        self
    }

    /// The generic function this declaration is an instance of.
    pub fn generic_instance(&self) -> Option<&str> {
        self.generic_instance.as_deref()
    }

    /// This C++ function, calling methods on receivers that may be objects of
    /// derived classes.
    pub(crate) fn with_receiver_calls(mut self, calls: Vec<CppReceiverCall>) -> Self {
        self.receiver_calls = calls;
        self
    }

    /// Its calls of methods on receivers that may be objects of derived
    /// classes.
    pub fn receiver_calls(&self) -> &[CppReceiverCall] {
        &self.receiver_calls
    }

    /// The method's source path, when its execution name encodes a path
    /// or a particular overload.
    pub fn cpp_call_path(&self, callee: &str) -> Option<String> {
        use crate::languages::cpp::names::cpp_display_name;
        let paths = self.cpp_overload_paths.as_ref()?;
        match paths.get(callee) {
            Some(path) => Some(cpp_display_name(path).unwrap_or_else(|| path.clone())),
            None => cpp_display_name(callee),
        }
    }

    pub fn has_cpp_call_paths(&self) -> bool {
        self.cpp_overload_paths.is_some()
    }

    pub fn has_cpp_virtual_call(&self) -> bool {
        self.cpp_virtual
    }

    pub(crate) fn with_cpp_virtual_call(mut self) -> Self {
        self.cpp_virtual = true;
        self
    }

    /// A closure's function whose first `count` parameters are captures.
    pub(crate) fn with_closure_captures(mut self, count: usize) -> Self {
        self.closure_captures = count;
        self
    }

    /// The parameters that are a closure's captures; empty for any other
    /// function.
    pub fn closure_captures(&self) -> &[ImportedParameter] {
        &self.parameters[..self.closure_captures.min(self.parameters.len())]
    }

    pub fn has_positional_parameters(&self) -> bool {
        self.positional_parameters
    }

    /// This declaration with its positional parameters named as a sidecar
    /// head names them, or `None` when its parameters have their own names
    /// or the head has a different arity. Types stay the declaration's, so
    /// the head is still checked against them.
    pub fn named_by_head<'n>(
        &self,
        names: impl ExactSizeIterator<Item = (&'n str, crate::kernel::BindingName)>,
    ) -> Option<Self> {
        if !self.positional_parameters || names.len() != self.parameters.len() {
            return None;
        }
        let mut named = self.clone();
        for (parameter, (name, _)) in named.parameters.iter_mut().zip(names) {
            parameter.name = if parameter.name.reference_referent().is_some() {
                crate::kernel::BindingName::reference_carrier(name)
            } else {
                name.to_string().into()
            };
        }
        named.positional_parameters = false;
        Some(named)
    }

    pub fn requires_read_only_contract(&self) -> bool {
        self.requires_read_only_contract
    }

    pub fn returns_reference(&self) -> bool {
        self.return_reference
    }

    pub fn return_pointee_is_constant(&self) -> bool {
        self.return_pointee_constant
    }

    /// Preserve the compiler's signature and ABI, but expose no executable
    /// statements or call edges past a local interface boundary.
    pub fn assume_interface(&mut self) {
        self.body = CStatement::Skip;
        self.inline_body = false;
        self.receiver_calls.clear();
        self.opaque_exception_constructor = None;
        if self.prelowered_kernel_function.is_some() {
            // Preserve the original declarations before discarding their body.
            self.local_types = LocalTypes::Declared(self.shared_local_types());
        }
        if let Some(function) = self.prelowered_kernel_function.take() {
            self.prelowered_kernel_function =
                Some(function.with_body(crate::kernel::api::program_skip()));
        }
    }

    /// A bodiless declaration of the method, used to lower its virtual interface.
    pub fn cpp_virtual_declaration(&self) -> Self {
        let mut alias =
            Self::external(self.return_type, self.name.clone(), self.parameters.clone());
        alias.return_pointee_constant = self.return_pointee_constant;
        alias.return_reference = self.return_reference;
        alias.requires_read_only_contract = self.requires_read_only_contract;
        alias.requires_nonthrowing_contract = self.requires_nonthrowing_contract;
        alias
    }

    pub fn external(
        return_type: InterfaceType,
        name: String,
        parameters: Vec<ImportedParameter>,
    ) -> Self {
        Self {
            return_type,
            return_pointee_constant: false,
            return_reference: false,
            aggregate_return_mode: crate::kernel::AggregateReturnMode::Copy,
            source_name: name.clone(),
            name,
            interface_only: false,
            inline_body: false,
            requires_read_only_contract: false,
            requires_nonthrowing_contract: false,
            positional_parameters: false,
            closure_captures: 0,
            trait_interface: None,
            pure_cpp_override: false,
            pure_virtual: false,
            generic_instance: None,
            rust_destructor: None,
            cpp_virtual: false,
            receiver_calls: Vec::new(),
            program_entry_state: None,
            shared_static_storage: false,
            callee_static_storage: Vec::new(),
            prelowered_kernel_function: None,
            opaque_exception_constructor: None,
            parameters,
            body: CStatement::Skip,
            callback_statement_sources: std::sync::Arc::default(),
            control_targets: BTreeMap::new(),
            structs: DeclarationMap::new(),
            prepared_record_layouts: std::sync::Arc::default(),
            cpp_overload_paths: None,
            cpp_declaration: None,
            cpp_link_symbol: None,
            cpp_source_signature: None,
            enums: DeclarationMap::new(),
            unions: DeclarationMap::new(),
            globals: DeclarationMap::new(),
            global_arrays: DeclarationMap::new(),
            global_aggregates: DeclarationMap::new(),
            global_aggregate_arrays: DeclarationMap::new(),
            static_locals: BTreeMap::new(),
            static_arrays: BTreeMap::new(),
            storage_types: std::sync::Arc::default(),
            static_aggregates: BTreeMap::new(),
            static_aggregate_arrays: BTreeMap::new(),
            local_types: LocalTypes::Declared(Arc::default()),
            local_references: BTreeSet::new(),
            file_literals: Default::default(),
            string_literals: Vec::new(),
            loop_iterators: Vec::new(),
            body_end_scope: None,
            parameter_scope: None,
            source_sites: None,
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn callback_statement_sources(
        &self,
    ) -> &std::sync::Arc<BTreeMap<crate::kernel::BindingName, CExpression>> {
        &self.callback_statement_sources
    }

    pub fn source_name(&self) -> &str {
        &self.source_name
    }

    pub fn parameters(&self) -> &[ImportedParameter] {
        &self.parameters
    }

    /// This declaration with contract value parameters after its C
    /// parameters, so a contract that reads them lowers as it lowers the C
    /// parameters. The lowered function moves them back out of its C
    /// parameters ([`crate::kernel::ProgramFunction::with_trailing_value_parameters`]).
    pub fn with_trailing_value_parameters(
        &self,
        parameters: impl IntoIterator<Item = ImportedParameter>,
    ) -> Self {
        let mut function = self.clone();
        let first = function.parameters.len();
        function.parameters.extend(parameters);
        if let Some(lowered) = function.prelowered_kernel_function.as_mut() {
            // Contract lowering moves these parameters back out of the
            // executable signature. Give it the same suffix as the import.
            lowered.extend_parameters(
                function.parameters[first..]
                    .iter()
                    .map(ImportedParameter::to_kernel_parameter),
            );
        }
        function
    }

    pub fn return_type(&self) -> InterfaceType {
        self.return_type
    }

    pub fn return_struct_name(&self) -> Option<&str> {
        self.return_type.struct_name()
    }

    pub fn return_pointer_struct_name(&self) -> Option<&str> {
        self.return_type.pointee()?.base_type().struct_name()
    }

    pub fn body(&self) -> &CStatement {
        &self.body
    }

    pub(crate) fn with_prelowered_kernel_function(
        mut self,
        function: crate::kernel::ProgramFunction,
    ) -> Self {
        self.local_types = LocalTypes::FromBody(Arc::default());
        self.prelowered_kernel_function = Some(function);
        self
    }

    pub fn prelowered_kernel_function(&self) -> Option<&crate::kernel::ProgramFunction> {
        self.prelowered_kernel_function.as_ref()
    }

    /// Whether `self` and `other` are the same definition apart from how
    /// their callers use them: whether a caller observes a call inside an
    /// expression, which requires a read-only contract.
    pub fn same_definition_apart_from_uses(&self, other: &Self) -> bool {
        let mut other = other.clone();
        other.requires_read_only_contract = self.requires_read_only_contract;
        other.cpp_virtual = self.cpp_virtual;
        other.cpp_overload_paths = self.cpp_overload_paths.clone();
        other.cpp_declaration = self.cpp_declaration.clone();
        other.cpp_link_symbol = self.cpp_link_symbol.clone();
        other.cpp_source_signature = self.cpp_source_signature.clone();
        // Every record of its source; the linker compares each by name.
        other.prepared_record_layouts = self.prepared_record_layouts.clone();
        *self == other
    }

    /// Whether `self` and `other` are one C++ function of a linked program: a
    /// function with internal linkage is its own source's, whatever another
    /// source declares under its name.
    pub fn declares_same_cpp_function(&self, other: &Self) -> bool {
        self.shares_cpp_declaration(other) && self.cpp_link_symbol == other.cpp_link_symbol
    }

    /// Whether Clang identifies both by one declaration, which two functions
    /// the linker keeps apart can share.
    pub(crate) fn shares_cpp_declaration(&self, other: &Self) -> bool {
        self.cpp_declaration == other.cpp_declaration
    }

    /// The linker symbol of an externally visible C++ project function, when
    /// its capture records it.
    pub(crate) fn cpp_link_symbol(&self) -> Option<&std::sync::Arc<str>> {
        self.cpp_link_symbol.as_ref()
    }

    /// Whether `self` and `other` declare the same interface: what a call
    /// through either binds, whatever each names its parameters. Two
    /// translation units of one project may each declare a function in
    /// their own words.
    pub fn declares_same_interface(&self, other: &Self) -> bool {
        let unnamed = |parameters: &[ImportedParameter]| {
            parameters
                .iter()
                .map(|parameter| ImportedParameter {
                    name: (String::new()).into(),
                    ..parameter.clone()
                })
                .collect::<Vec<_>>()
        };
        self.name == other.name
            && self.source_name == other.source_name
            && self.return_type == other.return_type
            && self.return_pointee_constant == other.return_pointee_constant
            && self.return_reference == other.return_reference
            && self.aggregate_return_mode == other.aggregate_return_mode
            && self.requires_nonthrowing_contract == other.requires_nonthrowing_contract
            && self.positional_parameters == other.positional_parameters
            && self.closure_captures == other.closure_captures
            && unnamed(&self.parameters) == unnamed(&other.parameters)
    }

    /// The name and construction-return mode of the kernel function
    /// [`Self::to_kernel_function`] builds, without lowering its body.
    pub fn kernel_name(&self) -> &str {
        self.prelowered_kernel_function
            .as_ref()
            .map_or(&self.name, |function| function.name())
    }

    pub fn returns_by_construction(&self) -> bool {
        match &self.prelowered_kernel_function {
            Some(function) => {
                function.contract_interface().aggregate_return_mode()
                    == crate::kernel::AggregateReturnMode::Construction
            }
            None => {
                self.return_type.struct_name().is_some()
                    && self.aggregate_return_mode
                        == crate::kernel::AggregateReturnMode::Construction
            }
        }
    }

    /// The nominal layouts a native frontend prepared, shared across its
    /// functions, by record name.
    pub fn prepared_record_layouts(&self) -> &std::sync::Arc<BTreeMap<String, RecordLayout>> {
        &self.prepared_record_layouts
    }

    pub fn record_layout(&self, name: &str) -> Option<&RecordLayout> {
        crate::instrumentation::record_deterministic_work(1);
        self.prepared_record_layouts
            .get(name)
            .or_else(|| self.structs.get(name))
    }

    pub fn structs(&self) -> &DeclarationMap<RecordLayout> {
        &self.structs
    }

    pub fn enums(&self) -> &DeclarationMap<CEnumDefinition> {
        &self.enums
    }

    pub fn unions(&self) -> &DeclarationMap<CUnionLayout> {
        &self.unions
    }

    pub fn globals(&self) -> &DeclarationMap<CGlobal> {
        &self.globals
    }

    pub fn global_arrays(&self) -> &DeclarationMap<CGlobalArray> {
        &self.global_arrays
    }

    pub fn global_aggregates(&self) -> &DeclarationMap<CGlobalAggregate> {
        &self.global_aggregates
    }

    pub fn global_aggregate_arrays(&self) -> &DeclarationMap<CGlobalAggregateArray> {
        &self.global_aggregate_arrays
    }

    fn local_type_index(&self) -> &Arc<LocalTypeMap> {
        match &self.local_types {
            LocalTypes::Declared(types) => types,
            LocalTypes::FromBody(index) => index.get_or_init(|| {
                let function = self
                    .prelowered_kernel_function()
                    .expect("a body-derived local index has a prelowered function");
                declared_local_types(function.body()).into()
            }),
        }
    }

    /// The declared type of each automatic local, by lexical binding.
    pub fn local_types(&self) -> &BTreeMap<BindingName, InterfaceType> {
        self.local_type_index()
    }

    pub fn local_struct_pointers(&self) -> impl Iterator<Item = (&BindingName, &'static str)> {
        self.local_types()
            .iter()
            .filter_map(|(binding, ty)| Some((binding, ty.pointee()?.struct_name()?)))
    }

    pub fn local_struct_values(&self) -> impl Iterator<Item = (&BindingName, &'static str)> {
        self.local_types()
            .iter()
            .filter_map(|(binding, ty)| Some((binding, ty.struct_name()?)))
    }

    pub(crate) fn with_struct_pointer_return(mut self, name: String, layout: RecordLayout) -> Self {
        self.return_type = InterfaceType::struct_type(&name).ptr();
        self.structs.insert(name, layout);
        self
    }

    /// Preserve a foreign adapter's by-value return identity for sidecar checks.
    pub fn with_struct_return(mut self, name: String, layout: RecordLayout) -> Self {
        self.return_type = InterfaceType::struct_type(&name);
        self.structs.insert(name, layout);
        self
    }

    pub(crate) fn with_aggregate_return_mode(
        mut self,
        mode: crate::kernel::AggregateReturnMode,
    ) -> Self {
        self.aggregate_return_mode = mode;
        self
    }

    pub(crate) fn with_source_sites(mut self, sites: SourceSites) -> Self {
        self.source_sites = Some(std::sync::Arc::new(sites));
        self
    }

    /// The statements as written each region of the lowered body comes from.
    pub fn source_sites(&self) -> Option<&SourceSites> {
        self.source_sites.as_deref()
    }

    pub(crate) fn with_loop_iterators(mut self, iterators: Vec<Option<RustLoopIterator>>) -> Self {
        self.loop_iterators = iterators;
        self
    }

    pub fn shared_local_types(&self) -> std::sync::Arc<BTreeMap<BindingName, InterfaceType>> {
        self.local_type_index().clone()
    }

    /// The type of every object the body declares: its locals and statics.
    pub fn body_object_types(&self) -> std::sync::Arc<BTreeMap<BindingName, InterfaceType>> {
        let mut types = self.shared_local_types();
        let statics = (self.static_locals.values())
            .map(|local| (local.kernel_name(), local.interface_type()))
            .chain(
                (self.static_arrays.values())
                    .map(|array| (array.kernel_name(), array.interface_type())),
            )
            .chain((self.static_aggregates.values()).map(|record| {
                let ty = InterfaceType::struct_type(record.struct_name());
                (record.kernel_name(), ty)
            }))
            .chain(
                (self.static_aggregate_arrays.values())
                    .map(|array| (array.kernel_name(), array.interface_type())),
            )
            .map(|(name, ty)| (name.clone(), ty))
            .collect::<Vec<_>>();
        if !statics.is_empty() {
            std::sync::Arc::make_mut(&mut types).extend(statics);
        }
        types
    }

    /// Whether an object declared outside the function has this spelling.
    pub fn declares_at_file_scope(&self, spelling: &str) -> bool {
        self.globals.contains_key(spelling)
            || self.global_arrays.contains_key(spelling)
            || self.global_aggregates.contains_key(spelling)
            || self.global_aggregate_arrays.contains_key(spelling)
    }

    /// The declarations visible at the end of a C function's body; see the
    /// field.
    pub fn body_end_scope(&self) -> Option<&crate::languages::c::syntax::CSourceBindings> {
        self.body_end_scope.as_ref()
    }

    /// The declarations visible before a C function's body opens; see the
    /// field.
    pub fn parameter_scope(&self) -> Option<&crate::languages::c::syntax::CSourceBindings> {
        self.parameter_scope.as_ref()
    }

    /// The iterator each loop advances, by loop index, for a Rust function.
    pub fn loop_iterators(&self) -> &[Option<RustLoopIterator>] {
        &self.loop_iterators
    }

    pub(crate) fn with_local_references(
        mut self,
        references: BTreeSet<crate::kernel::BindingName>,
    ) -> Self {
        self.local_references = references;
        self
    }

    /// The automatic locals of reference type, by source name. A proof names
    /// one as it names a reference parameter: the name is the referent.
    pub fn local_references(&self) -> &BTreeSet<crate::kernel::BindingName> {
        &self.local_references
    }

    pub fn string_literals(&self) -> &[CStringLiteral] {
        &self.string_literals
    }

    /// Install the linked objects together so the declaration index is
    /// built once, after the record declarations and arrays are visible.
    pub fn with_global_storage(
        mut self,
        globals: DeclarationMap<CGlobal>,
        global_arrays: DeclarationMap<CGlobalArray>,
        global_aggregates: DeclarationMap<CGlobalAggregate>,
        global_aggregate_arrays: DeclarationMap<CGlobalAggregateArray>,
    ) -> Self {
        self.globals = globals;
        self.global_arrays = global_arrays;
        self.global_aggregates = global_aggregates;
        self.global_aggregate_arrays = global_aggregate_arrays;
        self.index_storage_types()
    }

    pub fn body_kernel_statement(&self) -> crate::kernel::ProgramStatement {
        self.body
            .to_kernel_statement_with_control_targets(&self.control_targets)
    }

    pub fn control_targets(&self) -> &BTreeMap<String, (crate::kernel::ControlTargetId, usize)> {
        &self.control_targets
    }
}

impl RecordLayout {
    pub fn named(mut self, name: &str) -> Self {
        self.record = Some(InterfaceType::struct_type(name));
        self
    }

    /// Relate a physical layout to one logical constructor. Every field
    /// must occur exactly once, even when several have the same type.
    pub fn bind_product(
        &mut self,
        value_type: crate::kernel::TypeParameterName,
        fields: Vec<String>,
    ) -> Result<(), String> {
        let schema = value_type.algebraic_type();
        let [variant] = schema.variants() else {
            return Err("expected one constructor for an inline record".into());
        };
        crate::instrumentation::record_deterministic_work(fields.len());
        let mut seen = BTreeSet::new();
        if fields.len() != variant.fields.len()
            || fields.len() != self.fields.len()
            || fields
                .iter()
                .any(|field| !seen.insert(field) || !self.fields.contains_key(field))
        {
            return Err("record fields do not match its value constructor".into());
        }
        self.product = Some(Arc::new(RecordProduct {
            value_type,
            variant: variant.name.clone(),
            fields: fields.into(),
        }));
        Ok(())
    }

    pub fn product(&self) -> Option<&RecordProduct> {
        self.product.as_deref()
    }

    pub fn record_type(&self) -> Option<InterfaceType> {
        self.record
    }

    pub(crate) fn index_fields(
        fields: &BTreeMap<String, RecordField>,
    ) -> Vec<(crate::kernel::LayoutOffset, String)> {
        let mut offsets: Vec<_> = fields
            .iter()
            .map(|(name, field)| {
                crate::instrumentation::record_deterministic_work(1);
                (field.offset(), name.clone())
            })
            .collect();
        offsets.sort_unstable();
        offsets
    }

    /// Seek to a member without walking the fields before it. A layout
    /// with a symbolic suffix orders the known prefix before that suffix.
    pub fn fields_from_byte_offset(
        &self,
        offset: u32,
    ) -> impl Iterator<Item = (&str, &RecordField)> {
        let first = self
            .fields_by_offset
            .partition_point(|(at, _)| *at < offset.into());
        self.fields_by_offset[first..].iter().map(|(_, name)| {
            crate::instrumentation::record_deterministic_work(1);
            (name.as_str(), &self.fields[name])
        })
    }

    /// The byte offset of each `_Bool` member, embedded structs' included. An
    /// array's elements are left out, so there are no more offsets than the
    /// declarations have members.
    pub fn boolean_offsets(&self) -> impl Iterator<Item = u32> + '_ {
        self.aggregate_fields.iter().filter_map(|field| {
            // A flattened member of an array of structs is `name[index].member`.
            let element = field.name.contains('[');
            (field.interface_type == InterfaceType::Bool && !element)
                .then(|| field.offset.bytes())?
        })
    }

    /// The embedded struct whose bytes contain `offset`, found without
    /// walking the fields before it.
    pub fn embedded_struct_at(&self, offset: u32) -> Option<(&str, &RecordField)> {
        crate::instrumentation::record_deterministic_work(1);
        let end = self
            .fields_by_offset
            .partition_point(|(at, _)| *at <= offset.into());
        let (at, name) = self.fields_by_offset[..end].last()?;
        let field = &self.fields[name];
        (field.struct_name().is_some()
            && field.array_shape().is_none()
            && offset - at.bytes()? < field.byte_width())
        .then_some((name.as_str(), field))
    }

    pub fn embedded_struct_field(&self, offset: u32, target: &str) -> Option<&str> {
        self.fields_from_byte_offset(offset)
            .take_while(|(_, field)| field.offset().bytes() == Some(offset))
            .find_map(|(name, field)| {
                (field.interface_type().struct_name() == Some(target)).then_some(name)
            })
    }

    pub fn class(&self) -> Option<&crate::kernel::effective_type::CStructClass> {
        self.class.as_ref()
    }

    /// Constructs the proof-facing view of a flat, compiler-laid-out record.
    ///
    /// This is intentionally narrower than the C parser's aggregate builder:
    /// the initial C++ object slice admits only scalar `int` and `int*` fields
    /// and carries their already-decided ABI offsets across the frontend
    /// boundary without reconstructing source text.
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_explicit_fields(
        fields: Vec<(String, InterfaceType, u32, u32)>,
        size_bytes: u32,
        alignment_bytes: u32,
    ) -> Result<Self, String> {
        Self::from_explicit_fields_with_structs(
            fields,
            size_bytes,
            alignment_bytes,
            &BTreeMap::new(),
        )
    }

    /// Marks a pointer field's pointee const, as an imported record's
    /// `const T*` field is: reads through it are allowed, writes refused.
    pub(crate) fn mark_pointee_constant(&mut self, name: &str) -> Result<(), String> {
        let field = self
            .fields
            .get_mut(name)
            .filter(|field| field.interface_type.is_thin_pointer())
            .ok_or_else(|| format!("explicit struct field `{name}` is not a pointer"))?;
        field.pointee_constant = true;
        Ok(())
    }

    /// Imported embedded declarations use the same nominal field metadata and
    /// physical leaf layout as C structs. Bound materialized leaves before copying
    /// any nested layout, including a shared declaration used more than once.
    /// The layout of an instance of a generic struct at an abstract type,
    /// `name`, with `fields` in declaration order: its size and each field's
    /// offset are terms of the [`crate::kernel::SymbolicLayoutName`] it
    /// registers. A field is a scalar, a pointer, or a value of an abstract
    /// type, which takes `sizeof(T)` bytes. Alignment stays the importer's
    /// bound, `alignment_bytes`.
    pub(crate) fn symbolic(
        name: &str,
        fields: Vec<(String, InterfaceType)>,
        alignment_bytes: u32,
    ) -> Result<Self, String> {
        if alignment_bytes == 0 || !alignment_bytes.is_power_of_two() {
            return Err("symbolic struct layout has invalid alignment".into());
        }
        let layout = crate::kernel::SymbolicLayoutName::intern(
            name,
            fields
                .iter()
                .map(|(field, interface_type)| (field.clone(), interface_type.to_kernel_type()))
                .collect(),
        );
        let extents = fields
            .iter()
            .map(|(field, interface_type)| {
                (
                    field.clone(),
                    crate::kernel::AccessExtent::of_type(interface_type.to_kernel_type()),
                )
            })
            .collect::<Vec<_>>();
        let mut named_fields = BTreeMap::new();
        let mut aggregate_fields = Vec::with_capacity(fields.len());
        for (index, ((field, interface_type), (_, extent))) in
            fields.into_iter().zip(extents).enumerate()
        {
            if !matches!(
                interface_type,
                InterfaceType::Parameter(_)
                    | InterfaceType::Bool
                    | InterfaceType::UInt8
                    | InterfaceType::Int8
                    | InterfaceType::UInt16
                    | InterfaceType::Int16
                    | InterfaceType::Int32
                    | InterfaceType::UInt32
                    | InterfaceType::Int64(_)
                    | InterfaceType::UInt64(_)
                    | InterfaceType::Pointer(_)
            ) {
                return Err(format!(
                    "symbolic struct field `{field}` has unsupported type"
                ));
            }
            let offset = crate::kernel::LayoutOffset::Field(layout, index as u32);
            let record_field = RecordField {
                interface_type,
                long_double: false,
                pointee_constant: false,
                enum_name: None,
                offset,
                byte_width: extent.bytes().unwrap_or(0),
                rust_type: None,
            };
            if named_fields.insert(field.clone(), record_field).is_some() {
                return Err(format!("duplicate symbolic struct field `{field}`"));
            }
            aggregate_fields.push(RecordScalarField {
                pointee_constant: false,
                name: field,
                offset,
                interface_type,
            });
        }
        Ok(Self {
            fields_by_offset: Self::index_fields(&named_fields),
            fields: named_fields,
            aggregate_fields,
            aggregate_unions: Vec::new(),
            product: None,
            rust_drop_glue: false,
            bit_field_bytes: None,
            size: crate::kernel::LayoutSize::Of(layout),
            alignment_bytes,
            class: None,
            record: None,
        })
    }

    /// A class template instance's layout in a language that places fields
    /// in declaration order: the `prefix` fields, before any field an
    /// abstract type sizes or aligns, keep their byte offsets, and every
    /// `suffix` field is at an `offsetof` term of the
    /// [`crate::kernel::SymbolicLayoutName`] it registers, as are the size.
    /// `reserved_prefix` bytes belong to no field (a vtable pointer).
    /// `placeholder_size` bounds the prefix as the exporter laid it out.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn symbolic_with_prefix(
        name: &str,
        prefix: Vec<(String, InterfaceType, u32, u32)>,
        suffix: Vec<(String, InterfaceType)>,
        reserved_prefix: u32,
        placeholder_size: u32,
        alignment_bytes: u32,
        structs: &BTreeMap<String, Self>,
    ) -> Result<Self, String> {
        let mut layout = Self::from_explicit_fields_with_structs(
            prefix.clone(),
            placeholder_size,
            alignment_bytes,
            structs,
        )?;
        let mut fields = prefix
            .iter()
            .map(
                |(field, interface_type, offset, width)| crate::kernel::SymbolicField {
                    name: field.clone(),
                    field_type: (!matches!(interface_type, InterfaceType::Struct(_)))
                        .then(|| interface_type.to_kernel_type()),
                    extent: crate::kernel::AccessExtent::Bytes(*width),
                    fixed_offset: Some(*offset),
                },
            )
            .collect::<Vec<_>>();
        for (field, interface_type) in &suffix {
            if !matches!(
                interface_type,
                InterfaceType::Parameter(_)
                    | InterfaceType::Bool
                    | InterfaceType::UInt8
                    | InterfaceType::Int8
                    | InterfaceType::UInt16
                    | InterfaceType::Int16
                    | InterfaceType::Int32
                    | InterfaceType::UInt32
                    | InterfaceType::Int64(_)
                    | InterfaceType::UInt64(_)
                    | InterfaceType::Pointer(_)
            ) {
                return Err(format!(
                    "symbolic struct field `{field}` has unsupported type"
                ));
            }
            fields.push(crate::kernel::SymbolicField::placed(
                field.clone(),
                interface_type.to_kernel_type(),
            ));
        }
        let symbolic =
            crate::kernel::SymbolicLayoutName::intern_fields(name, fields, reserved_prefix);
        let first = prefix.len();
        for (index, (field, interface_type)) in suffix.into_iter().enumerate() {
            let offset = crate::kernel::LayoutOffset::Field(symbolic, (first + index) as u32);
            let record_field = RecordField {
                interface_type,
                long_double: false,
                pointee_constant: false,
                enum_name: None,
                offset,
                byte_width: crate::kernel::AccessExtent::of_type(interface_type.to_kernel_type())
                    .bytes()
                    .unwrap_or(0),
                rust_type: None,
            };
            if layout.fields.insert(field.clone(), record_field).is_some() {
                return Err(format!("duplicate symbolic struct field `{field}`"));
            }
            layout.fields_by_offset.push((offset, field.clone()));
            layout.aggregate_fields.push(RecordScalarField {
                pointee_constant: false,
                name: field,
                offset,
                interface_type,
            });
        }
        layout.size = crate::kernel::LayoutSize::Of(symbolic);
        Ok(layout)
    }

    pub(crate) fn from_explicit_fields_with_structs(
        fields: Vec<(String, InterfaceType, u32, u32)>,
        size_bytes: u32,
        alignment_bytes: u32,
        structs: &BTreeMap<String, Self>,
    ) -> Result<Self, String> {
        const MAX_EXPLICIT_LAYOUT_LEAVES: usize = 65_536;
        // A layout may name no field: a C++ polymorphic class whose only
        // state is its vtable pointer, which no contract reads. A Rust
        // struct of no fields, `struct Marker;`, has size 0.
        if alignment_bytes == 0
            || !alignment_bytes.is_power_of_two()
            || !size_bytes.is_multiple_of(alignment_bytes)
        {
            return Err("explicit struct layout has invalid size or alignment".into());
        }
        let mut named_fields = BTreeMap::new();
        let mut aggregate_fields = Vec::with_capacity(fields.len());
        let mut previous_end = 0u32;
        for (name, interface_type, offset_bytes, byte_width) in fields {
            // A pointer to this record does not embed a copy of its layout.
            let nested = interface_type
                .struct_name()
                .map(|name| {
                    structs
                        .get(name)
                        .ok_or_else(|| format!("unknown explicit embedded struct `{name}`"))
                })
                .transpose()?;
            let (expected_width, expected_alignment) = if let Some(layout) = nested {
                if !layout.aggregate_unions.is_empty() {
                    return Err(format!(
                        "explicit embedded struct field `{name}` has unsupported storage"
                    ));
                }
                (layout.size_bytes(), layout.alignment_bytes)
            } else {
                // The source profile decides which fields are admitted.
                // Their size and alignment come from the same type as a load.
                if !matches!(
                    interface_type,
                    InterfaceType::Array(
                        interned!(
                            InterfaceType::Int32 | InterfaceType::UInt32 | InterfaceType::UInt8
                        ),
                        _
                    ) | InterfaceType::Int8
                        | InterfaceType::UInt8
                        | InterfaceType::Int16
                        | InterfaceType::UInt16
                        | InterfaceType::Int32
                        | InterfaceType::UInt32
                        | InterfaceType::Int64(_)
                        | InterfaceType::UInt64(_)
                        | InterfaceType::Parameter(_)
                        | InterfaceType::Pointer(_)
                ) {
                    return Err(format!(
                        "explicit struct field `{name}` has unsupported type"
                    ));
                }
                let ty = interface_type.to_kernel_type();
                let width = ty
                    .checked_byte_width()
                    .filter(|width| *width <= i32::MAX as u32)
                    .ok_or_else(|| {
                        format!("explicit struct field `{name}` array exceeds modeled storage")
                    })?;
                (width, ty.abi_alignment())
            };
            let end = offset_bytes
                .checked_add(byte_width)
                .ok_or_else(|| format!("explicit struct field `{name}` layout overflows"))?;
            if name.is_empty()
                || byte_width != expected_width
                || alignment_bytes < expected_alignment
                || offset_bytes % expected_alignment != 0
                || (byte_width != 0 && offset_bytes < previous_end)
                || end > size_bytes
            {
                return Err(format!("explicit struct field `{name}` has invalid layout"));
            }
            if named_fields
                .insert(
                    name.clone(),
                    RecordField {
                        interface_type,
                        long_double: false,
                        pointee_constant: false,
                        enum_name: None,
                        offset: offset_bytes.into(),
                        byte_width,
                        rust_type: None,
                    },
                )
                .is_some()
            {
                return Err(format!("duplicate explicit struct field `{name}`"));
            }
            let added = nested.map_or(1, |layout| layout.aggregate_fields.len());
            if aggregate_fields.len().saturating_add(added) > MAX_EXPLICIT_LAYOUT_LEAVES {
                return Err(
                    "explicit struct layout exceeds the materialized leaf budget (65536)".into(),
                );
            }
            if let Some(layout) = nested {
                for field in &layout.aggregate_fields {
                    crate::instrumentation::record_deterministic_work(1);
                    aggregate_fields.push(RecordScalarField {
                        pointee_constant: field.pointee_constant,
                        name: format!("{name}.{}", field.name),
                        offset: offset_bytes
                            .checked_add(field.offset_bytes())
                            .ok_or("explicit embedded field offset overflows")?
                            .into(),
                        interface_type: field.interface_type,
                    });
                }
            } else {
                aggregate_fields.push(RecordScalarField {
                    pointee_constant: false,
                    name,
                    offset: offset_bytes.into(),
                    interface_type,
                });
            }
            previous_end = previous_end.max(end);
        }
        Ok(Self {
            fields_by_offset: Self::index_fields(&named_fields),
            fields: named_fields,
            aggregate_fields,
            aggregate_unions: Vec::new(),
            product: None,
            rust_drop_glue: false,
            bit_field_bytes: None,
            size: size_bytes.into(),
            alignment_bytes,
            class: None,
            record: None,
        })
    }

    /// The fields in declaration order: by offset, a fixed prefix's before
    /// the fields at `offsetof` terms, which follow their layout's order.
    pub fn fields_in_order(&self) -> Vec<(&str, &RecordField)> {
        self.fields_from_byte_offset(0).collect()
    }

    pub fn has_rust_drop_glue(&self) -> bool {
        self.rust_drop_glue
    }

    pub fn with_rust_field_type(mut self, field: &str, ty: String) -> Self {
        if let Some(record_field) = self.fields.get_mut(field) {
            record_field.rust_type = Some(ty);
        }
        self
    }

    /// Whether the record declares bit fields, which share storage units.
    pub fn has_bit_fields(&self) -> bool {
        self.bit_field_bytes.is_some()
    }

    pub fn fields(&self) -> &BTreeMap<String, RecordField> {
        &self.fields
    }

    pub fn field(&self, name: &str) -> Option<&RecordField> {
        self.fields.get(name)
    }

    /// The size of a concrete layout. A symbolic layout has [`Self::size`]
    /// only.
    pub fn size_bytes(&self) -> u32 {
        self.size.concrete()
    }

    pub fn size(&self) -> crate::kernel::LayoutSize {
        self.size
    }

    /// Where the resource slot of `field`, one of this layout's fields, ends:
    /// at the next field, or at the end of the object. A fixed-prefix field of
    /// a symbolic layout ends its slot at the next field at a number, else at
    /// its own bytes, since the fields after it are at terms. A field at a term
    /// has no numbered slot.
    pub fn field_slot_end(&self, field: &RecordField) -> Option<u32> {
        let offset = field.offset().bytes()?;
        let next = self
            .fields
            .values()
            .filter_map(|other| other.offset().bytes())
            .filter(|other| *other > offset)
            .min();
        Some(next.unwrap_or_else(|| {
            self.size
                .bytes()
                .unwrap_or_else(|| offset + field.extent().bytes().unwrap_or(0))
        }))
    }

    /// The symbolic layout this is, for an instance of a generic struct at
    /// an abstract type.
    pub fn symbolic_layout(&self) -> Option<crate::kernel::SymbolicLayoutName> {
        match self.size {
            crate::kernel::LayoutSize::Of(layout) => Some(layout),
            crate::kernel::LayoutSize::Bytes(_) => None,
        }
    }

    pub fn alignment_bytes(&self) -> u32 {
        self.alignment_bytes
    }

    pub(super) fn declared_class(&self) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.class
            .clone()
            .map(crate::kernel::effective_type::CAccessClass::Struct)
    }

    pub(super) fn to_kernel_result_layout(&self) -> crate::kernel::AggregateResultLayout {
        crate::kernel::AggregateResultLayout {
            layout: self.to_kernel_aggregate_layout(),
            declared_class: self.declared_class(),
        }
    }

    pub fn to_kernel_aggregate_layout(&self) -> crate::kernel::AggregateLayout {
        crate::kernel::AggregateLayout::with_unions(
            self.size,
            self.alignment_bytes,
            self.aggregate_fields
                .iter()
                .map(|field| {
                    crate::kernel::AggregateField::new(
                        &field.name,
                        field.offset,
                        field.interface_type.to_kernel_type(),
                    )
                })
                .collect(),
            self.aggregate_unions
                .iter()
                .map(|union| {
                    crate::kernel::AggregateUnion::new(
                        &union.name,
                        union.offset_bytes,
                        union.size_bytes,
                        union
                            .fields
                            .iter()
                            .map(|field| {
                                crate::kernel::AggregateUnionField::new(
                                    &field.name,
                                    field.offset_bytes,
                                    field.interface_type.to_kernel_type(),
                                )
                            })
                            .collect(),
                    )
                })
                .collect(),
        )
        .with_record(self.record.map(InterfaceType::to_kernel_type))
        .with_bit_field_bytes(self.bit_field_bytes.clone())
    }

    pub(super) fn aggregate_fields(&self) -> &[RecordScalarField] {
        &self.aggregate_fields
    }

    /// The leaf scalar or pointer field at concrete byte offset `offset_bytes`,
    /// including fields nested inside embedded structs (e.g. `_M_extent._M_extent_value`).
    pub fn scalar_field_at_byte_offset(
        &self,
        offset_bytes: u32,
    ) -> Option<(&str, crate::kernel::LayoutOffset, &InterfaceType, bool)> {
        self.aggregate_fields.iter().find_map(|field| {
            matches!(field.offset, crate::kernel::LayoutOffset::Bytes(bytes) if bytes == offset_bytes)
                .then_some((
                    field.name.as_str(),
                    field.offset,
                    &field.interface_type,
                    field.pointee_constant,
                ))
        })
    }

    /// The offset and kernel type of each scalar leaf.
    pub fn aggregate_leaf_types(
        &self,
    ) -> impl Iterator<Item = (u32, crate::kernel::ProgramType)> + '_ {
        self.aggregate_fields
            .iter()
            .map(|field| (field.offset_bytes(), field.interface_type.to_kernel_type()))
    }

    /// The byte runs that hold values: each scalar leaf at its offset, and
    /// each union's storage whole. The rest of the struct is padding, or the
    /// implicit vtable pointer of a C++ polymorphic class.
    pub fn value_byte_runs(&self) -> Vec<(u32, u32)> {
        self.aggregate_fields
            .iter()
            .map(|field| {
                (
                    field.offset_bytes(),
                    field.interface_type.to_kernel_type().byte_width(),
                )
            })
            .chain(
                self.aggregate_unions
                    .iter()
                    .map(|union| (union.offset_bytes, union.size_bytes)),
            )
            .collect()
    }

    /// Scalar leaves with their declared types, including embedded fields.
    /// A leaf of a symbolic layout can be at an `offsetof` term.
    pub fn typed_leaf_fields(
        &self,
    ) -> impl Iterator<Item = (&str, crate::kernel::LayoutOffset, InterfaceType)> {
        self.aggregate_fields
            .iter()
            .map(|field| (field.name.as_str(), field.offset, field.interface_type))
    }

    /// Each scalar leaf of the struct with its byte offset, embedded struct
    /// fields flattened to qualified paths such as `inner.count`. A field of
    /// a layout that depends on a type parameter has no byte offset and is
    /// left out.
    pub fn leaf_field_offsets(&self) -> impl Iterator<Item = (&str, u32)> {
        self.aggregate_fields
            .iter()
            .filter_map(|field| Some((field.name.as_str(), field.offset.bytes()?)))
    }
}

impl RecordField {
    pub fn rust_type(&self) -> Option<&str> {
        self.rust_type.as_deref()
    }

    pub fn is_long_double(&self) -> bool {
        self.long_double
    }

    pub fn pointee_is_constant(&self) -> bool {
        self.pointee_constant
    }

    pub fn interface_type(&self) -> InterfaceType {
        self.interface_type
    }

    /// The field's byte offset in a concrete layout. A symbolic layout's
    /// field has [`Self::offset`] only.
    pub fn offset_bytes(&self) -> u32 {
        self.offset.concrete()
    }

    pub fn offset(&self) -> crate::kernel::LayoutOffset {
        self.offset
    }

    /// The bytes a value of the field takes.
    pub fn extent(&self) -> crate::kernel::AccessExtent {
        match self.interface_type {
            InterfaceType::Parameter(parameter) if parameter.has_abstract_size() => {
                crate::kernel::AccessExtent::Object(parameter)
            }
            _ => crate::kernel::AccessExtent::Bytes(self.byte_width),
        }
    }

    pub fn struct_name(&self) -> Option<&str> {
        self.interface_type.base_type().struct_name()
    }

    pub fn enum_name(&self) -> Option<&str> {
        self.enum_name.as_deref()
    }

    pub fn union_name(&self) -> Option<&str> {
        self.interface_type.base_type().union_name()
    }

    pub fn function_pointer_signature(&self) -> Option<&CallbackInterface> {
        self.interface_type.callback()
    }

    /// The stride of an embedded record array in this declaration.
    /// The checked field extent includes every element, including padding.
    pub fn array_element_width(&self) -> Option<u32> {
        let (InterfaceType::Struct(_), count) = self.interface_type.flat_array_parts()? else {
            return None;
        };
        self.byte_width.checked_div(count)
    }

    pub fn array_shape(&self) -> Option<Vec<u32>> {
        self.interface_type.array_shape()
    }

    pub fn byte_width(&self) -> u32 {
        self.byte_width
    }
}

impl ImportedParameter {
    /// Attach the checked layout of the directly referenced record.
    pub fn with_pointee_struct_layout(mut self, layout: RecordLayout) -> Self {
        assert!(matches!(
            self.interface_type.pointee(),
            Some(InterfaceType::Struct(_))
        ));
        debug_assert!(
            layout
                .record_type()
                .is_none_or(|ty| Some(ty) == self.interface_type.pointee())
        );
        self.struct_layout = Some(layout);
        self
    }

    pub fn with_fixed_reference_bounds(
        mut self,
        bytes: impl Into<crate::kernel::LayoutSize>,
    ) -> Self {
        self.fixed_reference_bounds = Some(bytes.into());
        self
    }

    pub fn with_struct_value(mut self, layout: RecordLayout) -> Self {
        assert!(matches!(self.interface_type, InterfaceType::Struct(_)));
        debug_assert!(
            layout
                .record_type()
                .is_none_or(|ty| ty == self.interface_type)
        );
        self.struct_layout = Some(layout);
        self
    }

    /// A function-pointer parameter, typed by its signature.
    pub(crate) fn function_pointer(
        name: impl Into<crate::kernel::BindingName>,
        signature: CallbackInterface,
    ) -> Self {
        Self::from_binding(signature.pointer_type(), name)
    }

    pub fn from_binding(
        interface_type: InterfaceType,
        name: impl Into<crate::kernel::BindingName>,
    ) -> Self {
        Self {
            interface_type,
            name: name.into(),
            volatile: false,
            pointee_volatile: false,
            constant: false,
            pointee_constant: false,
            reference: false,
            struct_layout: None,
            fixed_reference_bounds: None,
        }
    }

    pub fn new(interface_type: InterfaceType, name: String) -> Self {
        Self::from_binding(interface_type, name)
    }

    pub fn name(&self) -> &str {
        self.name.source_name()
    }
    pub fn binding_name(&self) -> &crate::kernel::BindingName {
        &self.name
    }
    /// A contract's unresolved source name refers to this parameter; an
    /// explicit declaration reference must match its exact identity.
    pub fn matches_binding(&self, binding: &crate::kernel::BindingName) -> bool {
        binding == self.binding_name()
            || match (
                self.binding_name().reference_referent(),
                binding.reference_referent(),
            ) {
                (Some(actual), Some(written)) => written.is_named(actual.source_name()),
                (None, None) => binding.is_named(self.name()),
                _ => false,
            }
    }

    pub fn interface_type(&self) -> InterfaceType {
        self.interface_type
    }

    pub fn is_volatile(&self) -> bool {
        self.volatile
    }

    pub fn pointee_is_volatile(&self) -> bool {
        self.pointee_volatile
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn pointee_is_constant(&self) -> bool {
        self.pointee_constant
    }

    pub fn with_constant(mut self, constant: bool) -> Self {
        self.constant = constant;
        self
    }

    pub fn with_pointee_constant(mut self, pointee_constant: bool) -> Self {
        self.pointee_constant = pointee_constant;
        self
    }

    pub fn is_reference(&self) -> bool {
        self.reference
    }

    pub fn with_reference(mut self, reference: bool) -> Self {
        self.reference = reference;
        self
    }

    pub fn struct_name(&self) -> Option<&str> {
        self.interface_type.base_type().struct_name()
    }

    pub fn union_name(&self) -> Option<&str> {
        self.interface_type.base_type().union_name()
    }

    pub fn struct_layout(&self) -> Option<&RecordLayout> {
        self.struct_layout.as_ref()
    }

    pub fn pointee_struct_layout(&self) -> Option<&RecordLayout> {
        self.interface_type.pointee()?.struct_name()?;
        self.struct_layout()
    }

    /// C adjusts a record array parameter to a pointer but retains the
    /// source layout for indexing. Value parameters use that layout directly.
    pub fn array_element_width(&self) -> Option<u32> {
        self.pointee_struct_layout()?.size().bytes()
    }

    pub fn function_pointer_signature(&self) -> Option<&CallbackInterface> {
        self.interface_type.callback()
    }

    pub fn is_struct_value(&self) -> bool {
        matches!(self.interface_type, InterfaceType::Struct(_))
    }
}

/// An object whose representation a native Click byte-view cast may
/// inspect. For a record the layout, not the type alone, supplies the size.
/// This does not grant read permission or turn a pointer cell into bytes.
pub fn permits_byte_view(element: crate::kernel::ProgramType) -> bool {
    use crate::kernel::ProgramType;
    matches!(element, ProgramType::Struct(_) | ProgramType::Union(_))
        || (!element.is_pointer() && element.byte_width() > 0)
}

/// A canonical spelling of a kernel type when no source spelling is available.
/// Kernel types intentionally forget plain char and the rank of 64-bit integers.
impl From<ProgramType> for InterfaceType {
    fn from(mut ty: ProgramType) -> Self {
        let mut parents = Vec::new();
        while let ProgramType::Pointer(child)
        | ProgramType::Slice(child)
        | ProgramType::Array(child, _) = ty
        {
            parents.push(ty);
            ty = child.get();
        }
        let leaf = match ty {
            ProgramType::Parameter(name) => InterfaceType::Parameter(name),
            ProgramType::Struct(id) => InterfaceType::Struct(id),
            ProgramType::Union(id) => InterfaceType::Union(id),
            ProgramType::Pointer(_) | ProgramType::Array(..) | ProgramType::Slice(_) => {
                unreachable!("stripped constructors")
            }
            ProgramType::Opaque => InterfaceType::Opaque,
            ProgramType::Function(signature) => {
                InterfaceType::Function(CallbackInterface::from_kernel_signature(signature))
            }
            ProgramType::Void => InterfaceType::Void,
            ProgramType::Bool => InterfaceType::Bool,
            ProgramType::Int8 => InterfaceType::Int8,
            ProgramType::Int16 => InterfaceType::Int16,
            ProgramType::Int32 => InterfaceType::Int32,
            ProgramType::UInt8 => InterfaceType::UInt8,
            ProgramType::UInt16 => InterfaceType::UInt16,
            ProgramType::UInt32 => InterfaceType::UInt32,
            ProgramType::Int64 => InterfaceType::Int64(LongRank::Long),
            ProgramType::UInt64 => InterfaceType::UInt64(LongRank::Long),
            ProgramType::Int128 => InterfaceType::Int128,
            ProgramType::UInt128 => InterfaceType::UInt128,
            ProgramType::Float32 => InterfaceType::Float32,
            ProgramType::Float64 => InterfaceType::Float64,
            ProgramType::Str => InterfaceType::Str,
        };
        parents
            .into_iter()
            .rev()
            .fold(leaf, |child, parent| match parent {
                ProgramType::Pointer(_) => child.ptr(),
                ProgramType::Array(_, n) => child.array(n),
                ProgramType::Slice(_) => child.slice(),
                _ => unreachable!("declarator constructor"),
            })
    }
}

/// Bracketed subscripts for a flat element in a validated row-major array.
pub fn row_major_index_path(flat_index: u32, shape: &[u32]) -> String {
    let mut remaining = flat_index;
    let mut indexes = vec![0; shape.len()];
    for (dimension, length) in shape.iter().enumerate().rev() {
        indexes[dimension] = remaining % *length;
        remaining /= *length;
    }
    indexes
        .into_iter()
        .map(|index| format!("[{index}]"))
        .collect()
}

pub fn array_shape_element_count(shape: &[u32]) -> Option<u32> {
    shape.iter().copied().try_fold(1u32, u32::checked_mul)
}

pub fn integer_array_element(ty: crate::kernel::ProgramType) -> Option<crate::kernel::ProgramType> {
    ty.array_element_type()
        .filter(|&element| crate::kernel::MachineIntegerType::from_program_type(element).is_some())
}

impl InterfaceType {
    /// Integer types used by C and Click arithmetic conversions, including
    /// bool and plain char. These conversions exclude 128-bit integers.
    pub fn is_c_integer(self) -> bool {
        self == Self::Bool || super::c::syntax::is_non_bool_integer_type(self)
    }

    pub fn is_c_arithmetic(self) -> bool {
        self.is_c_integer() || matches!(self, Self::Float32 | Self::Float64)
    }

    pub fn callback(self) -> Option<&'static CallbackInterface> {
        match self.pointee()? {
            Self::Function(Some(signature)) => Some(signature.value()),
            _ => None,
        }
    }

    /// A by-value record is carried by the address of its result object.
    /// The signature also carries the object's checked layout and copy mode.
    pub fn kernel_result_type(self) -> crate::kernel::ProgramType {
        let ty = self.to_kernel_type();
        if matches!(self, Self::Struct(_)) {
            ty.ptr()
        } else {
            ty
        }
    }

    /// The kernel type of a value of this C type. Plain `char` types take
    /// the representation of their target's [`PlainChar::byte_type`], so
    /// this mapping needs no target of its own.
    pub fn to_kernel_type(self) -> crate::kernel::ProgramType {
        use crate::kernel::ProgramType;
        match self {
            Self::Parameter(name) => ProgramType::Parameter(name),
            Self::Struct(id) => ProgramType::Struct(id),
            Self::Union(id) => ProgramType::Union(id),
            Self::Pointer(target) => ProgramType::Pointer(target.projection()),
            Self::Array(element, length) => ProgramType::Array(element.projection(), length),
            Self::Opaque => ProgramType::Opaque,
            Self::Function(signature) => ProgramType::Function(
                signature.map_or(crate::kernel::CallbackSignature::UNSPECIFIED, |s| {
                    s.value().kernel_signature()
                }),
            ),
            Self::Void => ProgramType::Void,
            Self::Bool => ProgramType::Bool,
            Self::Int8 => ProgramType::Int8,
            Self::Int16 => ProgramType::Int16,
            Self::Int32 => ProgramType::Int32,
            Self::Char(plain) => plain.byte_type().to_kernel_type(),
            Self::UInt8 => ProgramType::UInt8,
            Self::UInt16 => ProgramType::UInt16,
            Self::UInt32 => ProgramType::UInt32,
            Self::Int64(_) => ProgramType::Int64,
            Self::UInt64(_) => ProgramType::UInt64,
            Self::Int128 => ProgramType::Int128,
            Self::UInt128 => ProgramType::UInt128,
            Self::Float32 => ProgramType::Float32,
            Self::Float64 => ProgramType::Float64,
            Self::Slice(element) => ProgramType::Slice(element.projection()),
            Self::Str => ProgramType::Str,
        }
    }
}

pub fn record_value_type(layout: &RecordLayout) -> InterfaceType {
    layout
        .record_type()
        .expect("a record declaration has a nominal type")
}

/// Prelowered frontends declare their locals in the program itself. Index
/// scalars, references and aggregates together, without resolving a nominal
/// type through its layout or flattening its pointer depth.
fn declared_local_types(
    body: &crate::kernel::ProgramStatement,
) -> BTreeMap<BindingName, InterfaceType> {
    use crate::kernel::ProgramStatement;
    let mut locals = BTreeMap::<BindingName, Option<ProgramType>>::new();
    let mut declare = |name: &BindingName, ty: Option<ProgramType>| {
        locals
            .entry(name.clone())
            .and_modify(|prior| {
                if *prior != ty {
                    *prior = None;
                }
            })
            .or_insert(ty);
    };
    let mut pending = vec![body];
    while let Some(statement) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match statement {
            ProgramStatement::Declare {
                name, program_type, ..
            } => declare(name.binding(), Some(*program_type)),
            ProgramStatement::DeclareAggregate { name, layout, .. } => {
                declare(
                    name.binding(),
                    match layout.program_type() {
                        ProgramType::Opaque => name.binding().program_type(),
                        ty => Some(ty),
                    },
                );
            }
            ProgramStatement::TryCatchInt32 { binding, .. } => {
                declare(binding, Some(ProgramType::Int32))
            }
            _ => {}
        }
        crate::kernel::for_each_statement_child(statement, |child| pending.push(child));
    }
    locals
        .into_iter()
        .filter_map(|(name, ty)| Some((name, InterfaceType::from(ty?))))
        .collect()
}

/// The iterator a Rust `for` loop advances: the local holding its state and
/// what it iterates.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RustLoopIterator {
    pub chunk_fields: Option<ChunkIteratorFields>,
    pub slice_fields: Option<SliceIteratorFields>,
    pub kind: RustIteratorKind,
    pub count_binding: Option<crate::kernel::BindingName>,
    pub range_bounds: Option<[crate::kernel::BindingName; 2]>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ChunkIteratorFields {
    /// `v`, the chunks still to come, one wide slice value
    /// (`design/rust-slice-values.md`, step 4c): `iter.v`, whose data
    /// pointer is `iter.v.as_ptr()` and count `iter.v.len()`.
    pub remaining: crate::kernel::BindingName,
    /// `rem`, the elements the chunks leave over, one wide slice value:
    /// `iter.rem`, `iter.rem.as_ptr()` and `iter.rem.len()`.
    pub remainder: crate::kernel::BindingName,
    pub size: crate::kernel::BindingName,
}

impl ChunkIteratorFields {
    pub fn bindings(&self) -> [&crate::kernel::BindingName; 3] {
        [&self.remaining, &self.remainder, &self.size]
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SliceIteratorFields {
    /// The slice the iterator still covers, one wide value
    /// (`design/rust-slice-values.md`, step 4b): `iter.as_slice()`, whose
    /// data pointer is `iter.as_slice().as_ptr()` and count `iter.len()`.
    pub slice: crate::kernel::BindingName,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum RustIteratorKind {
    /// `core::slice::Iter` or a shared array's iterator: the slice it still
    /// covers, which a proof reads as `iter.as_slice()`, with its data
    /// pointer `iter.as_slice().as_ptr()` and its length `iter.len()`.
    Slice,
    /// `Enumerate<Iter<T>>`: the slice iterator's fields and its count,
    /// which a proof reads as `iter.count`.
    Enumerate,
    /// `ChunksExact<u8>`: the remaining slice, remainder slice, and chunk
    /// size, which a proof reads as `iter.v`, `iter.rem` and
    /// `iter.chunk_size`, each slice with its `.as_ptr()` and `.len()`.
    Chunks,
    /// `Range`: its start and end bounds.
    Range,
    /// `RangeInclusive`: its start and end bounds, which can represent emptiness.
    RangeInclusive,
    /// A crate's own struct that implements `Iterator`: the struct itself,
    /// whose `next` the loop calls. A proof reads its fields as the
    /// program's local `iter` holds them, `iter.n`.
    User,
}

#[test]
fn explicit_narrow_fields_keep_their_signed_type_and_layout() {
    let fields = vec![
        ("left".into(), InterfaceType::Int8, 0, 1),
        ("right".into(), InterfaceType::Int16, 2, 2),
    ];
    let layout = RecordLayout::from_explicit_fields(fields.clone(), 4, 2).unwrap();
    for (name, ty, offset, width) in &fields {
        let field = layout.field(name).unwrap();
        assert_eq!(field.interface_type(), *ty);
        assert_eq!(field.offset_bytes(), *offset);
        assert_eq!(field.byte_width(), *width);
    }
    for (index, offset, width) in [(0, 0, 2), (1, 1, 2), (1, 2, 1)] {
        let mut invalid = fields.clone();
        invalid[index].2 = offset;
        invalid[index].3 = width;
        assert!(RecordLayout::from_explicit_fields(invalid, 4, 2).is_err());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/languages/interface.rs");
}

#[cfg(feature = "test-support")]
impl ImportedFunction {
    pub fn with_test_body(self, function: crate::kernel::ProgramFunction) -> Self {
        self.with_prelowered_kernel_function(function)
    }

    pub fn with_test_struct_return(self, name: String, layout: RecordLayout) -> Self {
        self.with_struct_return(name, layout)
    }
}

#[cfg(feature = "test-support")]
impl RecordLayout {
    pub fn symbolic_for_test(
        name: &str,
        fields: Vec<(String, InterfaceType)>,
        alignment_bytes: u32,
    ) -> Result<Self, String> {
        Self::symbolic(name, fields, alignment_bytes)
    }

    pub fn with_structs_for_test(
        fields: Vec<(String, InterfaceType, u32, u32)>,
        size_bytes: u32,
        alignment_bytes: u32,
        structs: &BTreeMap<String, Self>,
    ) -> Result<Self, String> {
        Self::from_explicit_fields_with_structs(fields, size_bytes, alignment_bytes, structs)
    }

    pub fn with_test_rust_field_type(self, field: &str, ty: String) -> Self {
        self.with_rust_field_type(field, ty)
    }
}

#[test]
fn interface_types_remain_compact() {
    assert!(std::mem::size_of::<InterfaceType>() <= 16);
}
