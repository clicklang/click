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
use crate::kernel::ArrayCell;
use std::collections::{BTreeMap, BTreeSet};

/// A C++ call whose receiver may be a derived object.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CppReceiverCall {
    pub method: String,
    pub dispatch: crate::kernel::CallDispatch,
    pub holder: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportedFunction {
    pub(super) program_entry_state: Option<std::sync::Arc<crate::kernel::ExecutionState>>,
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
    pub(super) return_struct_name: Option<String>,
    /// A foreign opaque declaration can retain result construction without
    /// carrying an executable body. Ordinary C aggregate results use Copy.
    pub(super) aggregate_return_mode: crate::kernel::AggregateReturnMode,
    pub(super) return_pointer_struct_name: Option<String>,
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
    /// The struct name of each automatic local of struct-pointer type, keyed
    /// by its C spelling. A sidecar names a local by that spelling, so this is
    /// what gives `have p->value == root->value` a layout for `p`; globals,
    /// static locals and aggregates already travel in the maps above. A
    /// spelling declared twice in one function with two struct types is
    /// dropped rather than guessed.
    pub(super) local_struct_pointers: BTreeMap<crate::kernel::BindingName, String>,
    /// Struct type of each unambiguous automatic struct value, indexed by
    /// the spelling a Click sidecar uses.
    pub(super) local_struct_values: BTreeMap<crate::kernel::BindingName, String>,
    /// The layout of the record each result step's pointer value points at,
    /// by step: a Rust `&mut self` operand staged for a call. A proof reads
    /// a field through that region's `.result` with it.
    pub(super) step_pointee_layouts: BTreeMap<u32, crate::kernel::AggregateLayout>,
    /// The automatic locals of reference type, by the name the source gives
    /// each. Its carrying pointer has a typed reference-carrier binding.
    pub(super) local_references: BTreeSet<crate::kernel::BindingName>,
    /// The automatic locals of pointer type, by C spelling. A sidecar
    /// comparison doing arithmetic on one keeps its C meaning. A spelling
    /// declared both as a pointer and not is left out.
    pub(super) local_pointers: BTreeSet<crate::kernel::BindingName>,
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
    /// For a function made from its signature, the declared type of each
    /// local it binds by its spelling alone: none for a bare signature, and a
    /// local of Rust's or C++'s body that its front end records.
    pub(super) spelled_local_types:
        Option<std::sync::Arc<BTreeMap<String, crate::kernel::ProgramType>>>,
    /// For a front end that lowers its own body, the statements as written
    /// each region of that body comes from.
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
    pub(super) struct_name: Option<String>,
    pub(super) union_name: Option<String>,
    pub(super) struct_layout: Option<RecordLayout>,
    /// The layout of the pointee when the parameter is a pointer to a struct,
    /// so `*p` resources can type the object's cells field by field.
    /// Distinct from `struct_layout`, which marks struct values and arrays.
    pub(super) pointee_struct_layout: Option<RecordLayout>,
    pub(super) function_pointer_signature: Option<CallbackInterface>,
    /// The ABI width of one element when the source parameter was declared as
    /// an array of structs. The imported type remains the compatible
    /// struct-pointer placeholder, while the kernel uses byte addressing for
    /// the lowered indexed field accesses.
    pub(super) array_element_width: Option<u32>,
    /// The struct a struct-pointer parameter points to, as a strict-aliasing
    /// class (`design/effective-types.md`).
    pub(super) pointee_struct_class: Option<crate::kernel::effective_type::CAccessClass>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum InterfaceType {
    /// Plain char is distinct from both `signed char` and `unsigned char` in
    /// C compatibility. Its signedness is the target's, fixed when the source
    /// is parsed: unsigned for the Linux kernel target, signed for x86-64
    /// user space. Its values and kernel representation are those of
    /// [`PlainChar::byte_type`].
    Char(PlainChar),
    CharPointer(PlainChar),
    CharPointerPointer(PlainChar),
    CharArray(PlainChar, u32),
    /// A value of an abstract type parameter, as in a generic Rust trait's
    /// interface; its kernel type is `ProgramType::Parameter`.
    Parameter(crate::kernel::TypeParameterName),
    /// A pointer to one, a Rust `&T`; its kernel type is
    /// `ProgramType::ParameterPointer`.
    ParameterPointer(crate::kernel::TypeParameterName),
    Void,
    Bool,
    /// An opaque pointer to an object of unknown type. It preserves pointer
    /// identity and provenance but deliberately has no pointee width, so it
    /// cannot be indexed, dereferenced, or used in pointer arithmetic until
    /// an explicit conversion supplies a modeled object type.
    VoidPointer,
    /// Opaque pointer to a `void *` result slot. The declaration model keeps
    /// its exact type without assuming that pthread_join writes through it.
    VoidPointerPointer,
    /// Click's untyped pointer `Pointer` ([`crate::kernel::ProgramType::OpaquePointer`]):
    /// a Click specification type, never a C declaration's type.
    Pointer,
    Int8,
    Int16,
    Int32,
    UInt8,
    UInt16,
    UInt32,
    /// `long` or `long long` ([`LongRank`]): distinct, incompatible C types
    /// with the same LP64 representation, which [`Self::erase_long_rank`]
    /// gives. The pointer, pointer-pointer and array forms carry the rank of
    /// their element type.
    Int64(LongRank),
    UInt64(LongRank),
    /// Kernel wide scalars; source parsing/admission remains unsupported.
    Int128,
    UInt128,
    Float32,
    Float64,
    Int8Pointer,
    Int16Pointer,
    UInt16Pointer,
    Int32Pointer,
    UInt8Pointer,
    UInt32Pointer,
    Int64Pointer(LongRank),
    Int128Pointer,
    UInt64Pointer(LongRank),
    UInt128Pointer,
    Float32Pointer,
    Float64Pointer,
    Int8PointerPointer,
    Int16PointerPointer,
    UInt16PointerPointer,
    Int32PointerPointer,
    UInt8PointerPointer,
    UInt32PointerPointer,
    Int64PointerPointer(LongRank),
    Int128PointerPointer,
    UInt64PointerPointer(LongRank),
    UInt128PointerPointer,
    Float32PointerPointer,
    Float64PointerPointer,
    /// A callback signature identified by a stable, structural signature key.
    /// The key is shared with the kernel type and is deliberately opaque to
    /// ordinary C expressions: function pointers are callable, not objects.
    FunctionPointer(crate::kernel::CallbackSignature),
    Int32Array(u32),
    UInt8Array(u32),
    Int8Array(u32),
    Int16Array(u32),
    UInt16Array(u32),
    UInt32Array(u32),
    Int64Array(LongRank, u32),
    Int128Array(u32),
    UInt64Array(LongRank, u32),
    UInt128Array(u32),
    Float32Array(u32),
    Float64Array(u32),
    /// An array of pointers. The kernel element erases the `long`/`long
    /// long` rank of a 64-bit integer pointee, which [`LongRank`] keeps (and
    /// is [`LongRank::Long`] for every other element).
    PointerArray(crate::kernel::PointerArrayElement, LongRank, u32),
    /// A Rust slice, `Slice<T>` (`&[T]`) or `Str` (`&str`): one wide
    /// pointer, its data pointer and its element count
    /// (`design/rust-slice-values.md`); its kernel type is
    /// `ProgramType::SlicePointer`.
    Slice(crate::kernel::SliceElement),
}

/// The nominal part of a callback signature that the kernel's structural
/// `ProgramType::FunctionPointer` deliberately does not carry.  The ABI signature
/// remains structural; these tags are checked while parsing C expressions so
/// `struct left *` and `struct right *` cannot silently become interchangeable
/// callback arguments.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallbackParameter {
    pub(super) interface_type: InterfaceType,
    pub(super) struct_name: Option<String>,
    pub(super) pointee_constant: bool,
}

/// Nominal metadata for a function-pointer type.  `interface_type` and the kernel
/// signature key still describe the ABI shape; `struct_name` retains the C
/// spelling needed for boundary checks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallbackInterface {
    pub(super) return_type: InterfaceType,
    pub(super) return_struct_name: Option<String>,
    pub(super) return_pointee_constant: bool,
    pub(super) parameters: Vec<CallbackParameter>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordLayout {
    pub(super) bit_field_bytes: Option<crate::kernel::BitFieldBytes>,
    pub(super) fields: BTreeMap<String, RecordField>,
    /// Declared embedded-object paths, indexed by byte offset and nominal type.
    pub(super) embedded_structs: BTreeMap<(u32, String), String>,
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
    pub(super) struct_name: Option<String>,
    pub(super) enum_name: Option<String>,
    pub(super) union_name: Option<String>,
    pub(super) function_pointer_signature: Option<CallbackInterface>,
    /// The ABI width of one element when this is an inline array of embedded
    /// structs. The imported type remains a byte-array placeholder, while
    /// member selection uses this metadata to preserve struct indexing.
    pub(super) array_element_width: Option<u32>,
    /// The fixed dimensions of a multidimensional inline array, in C's
    /// declared order. The shape is retained so indexing can be flattened
    /// with the correct row-major stride.
    pub(super) array_shape: Option<Vec<u32>>,
    /// A number, or in a symbolic layout the field's `offsetof` term.
    pub(super) offset: crate::kernel::LayoutOffset,
    /// The field's width; 0 for a value of an abstract type, whose extent is
    /// `sizeof(T)` ([`RecordField::extent`]).
    pub(super) byte_width: u32,
    /// A Rust box field, `Box<R>`, or an option of one, `Option<Box<R>>`,
    /// stored as the box's address: what its type resource is.
    pub(super) boxed: Option<BoxedField>,
}

/// A Rust field holding a box of the struct `record`, as its address, or an
/// option of one, null for `None`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoxedField {
    pub optional: bool,
    pub record: String,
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

    pub fn new(
        interface_type: InterfaceType,
        struct_name: Option<String>,
        pointee_constant: bool,
    ) -> Self {
        Self {
            interface_type,
            struct_name,
            pointee_constant,
        }
    }

    pub fn interface_type(&self) -> InterfaceType {
        self.interface_type
    }

    pub fn struct_name(&self) -> Option<&str> {
        self.struct_name.as_deref()
    }
}

impl CallbackInterface {
    pub fn new(
        return_type: InterfaceType,
        return_struct_name: Option<String>,
        parameters: Vec<CallbackParameter>,
        return_pointee_constant: bool,
    ) -> Self {
        Self {
            return_type,
            return_struct_name,
            parameters,
            return_pointee_constant,
        }
    }

    pub fn return_type(&self) -> InterfaceType {
        self.return_type
    }

    pub fn return_struct_name(&self) -> Option<&str> {
        self.return_struct_name.as_deref()
    }

    pub fn parameters(&self) -> &[CallbackParameter] {
        &self.parameters
    }
}

impl InterfaceType {
    /// The type as C spells it, `unsigned long *` or `char [8]`, for a
    /// diagnostic about a C or C++ declaration. `long` and `long long` keep
    /// their rank, which can be what differs. A type C has no spelling for,
    /// a Click `Pointer` or a Rust slice or type parameter, is spelled as
    /// Click spells it.
    pub fn c_spelling(self) -> String {
        use crate::kernel::PointerArrayElement as Element;
        let scalar = |interface_type: Self| -> Option<String> {
            Some(match interface_type {
                Self::Char(_) => "char".into(),
                Self::Void => "void".into(),
                Self::Bool => "_Bool".into(),
                Self::Int8 => "signed char".into(),
                Self::UInt8 => "unsigned char".into(),
                Self::Int16 => "short".into(),
                Self::UInt16 => "unsigned short".into(),
                Self::Int32 => "int".into(),
                Self::UInt32 => "unsigned int".into(),
                Self::Int64(rank) => rank.signed_spelling().into(),
                Self::UInt64(rank) => rank.unsigned_spelling().into(),
                Self::Int128 => "__int128".into(),
                Self::UInt128 => "unsigned __int128".into(),
                Self::Float32 => "float".into(),
                Self::Float64 => "double".into(),
                _ => return None,
            })
        };
        let pointer_element = |element: Element, rank: LongRank| -> &'static str {
            match element {
                Element::Void => "void *",
                Element::UnsignedPlainChar | Element::SignedPlainChar => "char *",
                Element::UnsignedPlainCharPointer | Element::SignedPlainCharPointer => "char **",
                Element::Int8 => "signed char *",
                Element::Int16 => "short *",
                Element::Int32 => "int *",
                Element::UInt8 => "unsigned char *",
                Element::UInt16 => "unsigned short *",
                Element::UInt32 => "unsigned int *",
                Element::Int64 => match rank {
                    LongRank::Long => "long *",
                    LongRank::LongLong => "long long *",
                },
                Element::UInt64 => match rank {
                    LongRank::Long => "unsigned long *",
                    LongRank::LongLong => "unsigned long long *",
                },
                Element::Int128 => "__int128 *",
                Element::UInt128 => "unsigned __int128 *",
                Element::Float32 => "float *",
                Element::Float64 => "double *",
            }
        };
        if let Some(spelling) = scalar(self) {
            return spelling;
        }
        match self {
            Self::CharPointer(_) => "char *".into(),
            Self::CharPointerPointer(_) => "char **".into(),
            Self::CharArray(_, length) => format!("char [{length}]"),
            Self::VoidPointer => "void *".into(),
            Self::VoidPointerPointer => "void **".into(),
            Self::Int8Pointer => "signed char *".into(),
            Self::Int16Pointer => "short *".into(),
            Self::UInt16Pointer => "unsigned short *".into(),
            Self::Int32Pointer => "int *".into(),
            Self::UInt8Pointer => "unsigned char *".into(),
            Self::UInt32Pointer => "unsigned int *".into(),
            Self::Int64Pointer(rank) => format!("{} *", rank.signed_spelling()),
            Self::UInt64Pointer(rank) => format!("{} *", rank.unsigned_spelling()),
            Self::Int128Pointer => "__int128 *".into(),
            Self::UInt128Pointer => "unsigned __int128 *".into(),
            Self::Float32Pointer => "float *".into(),
            Self::Float64Pointer => "double *".into(),
            Self::Int8PointerPointer => "signed char **".into(),
            Self::Int16PointerPointer => "short **".into(),
            Self::UInt16PointerPointer => "unsigned short **".into(),
            Self::Int32PointerPointer => "int **".into(),
            Self::UInt8PointerPointer => "unsigned char **".into(),
            Self::UInt32PointerPointer => "unsigned int **".into(),
            Self::Int64PointerPointer(rank) => format!("{} **", rank.signed_spelling()),
            Self::UInt64PointerPointer(rank) => format!("{} **", rank.unsigned_spelling()),
            Self::Int128PointerPointer => "__int128 **".into(),
            Self::UInt128PointerPointer => "unsigned __int128 **".into(),
            Self::Float32PointerPointer => "float **".into(),
            Self::Float64PointerPointer => "double **".into(),
            Self::FunctionPointer(_) => "function pointer".into(),
            Self::Int32Array(length) => format!("int [{length}]"),
            Self::UInt8Array(length) => format!("unsigned char [{length}]"),
            Self::Int8Array(length) => format!("signed char [{length}]"),
            Self::Int16Array(length) => format!("short [{length}]"),
            Self::UInt16Array(length) => format!("unsigned short [{length}]"),
            Self::UInt32Array(length) => format!("unsigned int [{length}]"),
            Self::Int64Array(rank, length) => format!("{} [{length}]", rank.signed_spelling()),
            Self::Int128Array(length) => format!("__int128 [{length}]"),
            Self::UInt64Array(rank, length) => {
                format!("{} [{length}]", rank.unsigned_spelling())
            }
            Self::UInt128Array(length) => format!("unsigned __int128 [{length}]"),
            Self::Float32Array(length) => format!("float [{length}]"),
            Self::Float64Array(length) => format!("double [{length}]"),
            Self::PointerArray(element, rank, length) => {
                format!("{}[{length}]", pointer_element(element, rank))
            }
            Self::Parameter(_) | Self::ParameterPointer(_) | Self::Pointer | Self::Slice(_) => {
                crate::kernel::program_type_spelling(self.to_kernel_type()).into()
            }
            Self::Char(_)
            | Self::Void
            | Self::Bool
            | Self::Int8
            | Self::UInt8
            | Self::Int16
            | Self::UInt16
            | Self::Int32
            | Self::UInt32
            | Self::Int64(_)
            | Self::UInt64(_)
            | Self::Int128
            | Self::UInt128
            | Self::Float32
            | Self::Float64 => unreachable!("spelled as a scalar above"),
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
        const L: LongRank = LongRank::Long;
        match self {
            Self::Int64(_) => Self::Int64(L),
            Self::UInt64(_) => Self::UInt64(L),
            Self::Int64Pointer(_) => Self::Int64Pointer(L),
            Self::UInt64Pointer(_) => Self::UInt64Pointer(L),
            Self::Int64PointerPointer(_) => Self::Int64PointerPointer(L),
            Self::UInt64PointerPointer(_) => Self::UInt64PointerPointer(L),
            Self::Int64Array(_, length) => Self::Int64Array(L, length),
            Self::UInt64Array(_, length) => Self::UInt64Array(L, length),
            Self::PointerArray(element, _, length) => Self::PointerArray(element, L, length),
            other => other,
        }
    }

    /// The `long`/`long long` rank of a 64-bit integer type or of the
    /// element type of its pointer, pointer-pointer, or array forms.
    pub fn long_rank(self) -> Option<LongRank> {
        match self {
            Self::Int64(rank)
            | Self::UInt64(rank)
            | Self::Int64Pointer(rank)
            | Self::UInt64Pointer(rank)
            | Self::Int64PointerPointer(rank)
            | Self::UInt64PointerPointer(rank)
            | Self::Int64Array(rank, _)
            | Self::UInt64Array(rank, _) => Some(rank),
            Self::PointerArray(element, rank, _) => {
                pointer_array_element_type(element, rank).long_rank()
            }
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
    objects: BTreeMap<crate::kernel::BindingName, crate::kernel::ProgramType>,
    array_elements: BTreeMap<crate::kernel::BindingName, crate::kernel::ProgramType>,
    /// The global and static struct objects and arrays of them, which have
    /// no scalar type, by spelling and kernel name.
    aggregates: BTreeSet<crate::kernel::BindingName>,
}

impl StorageTypes {
    pub(super) fn of(
        globals: &DeclarationMap<CGlobal>,
        global_arrays: &DeclarationMap<CGlobalArray>,
        static_locals: &BTreeMap<crate::kernel::BindingName, CStaticLocal>,
        static_arrays: &BTreeMap<crate::kernel::BindingName, CStaticArray>,
        aggregates: StorageAggregates<'_>,
    ) -> Self {
        let mut types = Self::default();
        for (spelling, aggregate) in aggregates.globals {
            types.aggregates.insert(spelling.as_str().into());
            types.aggregates.insert(aggregate.kernel_name().clone());
        }
        for (spelling, aggregate) in aggregates.global_arrays {
            types.aggregates.insert(spelling.as_str().into());
            types.aggregates.insert(aggregate.kernel_name().clone());
        }
        for aggregate in aggregates.statics.values() {
            types.aggregates.insert(aggregate.name().into());
            types.aggregates.insert(aggregate.kernel_name().clone());
        }
        for aggregate in aggregates.static_arrays.values() {
            types.aggregates.insert(aggregate.name().into());
            types.aggregates.insert(aggregate.kernel_name().clone());
        }
        let mut object = |spelling: &str, kernel_name: &crate::kernel::BindingName, ty| {
            types.objects.insert(kernel_name.clone(), ty);
            types.objects.insert(spelling.into(), ty);
        };
        for (spelling, global) in globals {
            object(
                spelling,
                global.kernel_name(),
                global.interface_type().to_kernel_type(),
            );
        }
        for static_local in static_locals.values() {
            object(
                static_local.name(),
                static_local.kernel_name(),
                static_local.interface_type().to_kernel_type(),
            );
        }
        let mut array = |spelling: &str, kernel_name: &crate::kernel::BindingName, ty| {
            types.array_elements.insert(kernel_name.clone(), ty);
            types.array_elements.insert(spelling.into(), ty);
        };
        for (spelling, global_array) in global_arrays {
            array(
                spelling,
                global_array.kernel_name(),
                global_array.element_type().to_kernel_type(),
            );
        }
        for static_array in static_arrays.values() {
            array(
                static_array.name(),
                static_array.kernel_name(),
                static_array.element_type().to_kernel_type(),
            );
        }
        types
    }
}

/// The global and static struct objects, and arrays of them, a function
/// sees, which `StorageTypes` records by name only.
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
    /// The declared type of the global or static scalar `name`.
    pub fn object_type(
        &self,
        name: &crate::kernel::BindingName,
    ) -> Option<crate::kernel::ProgramType> {
        self.0.objects.get(name).copied()
    }

    /// The declared element type of the global or static array `name`.
    pub fn array_element_type(
        &self,
        name: &crate::kernel::BindingName,
    ) -> Option<crate::kernel::ProgramType> {
        self.0.array_elements.get(name).copied()
    }

    /// Whether `name` is a global or static aggregate: a struct, or an
    /// array whose elements are structs or arrays.
    pub fn is_aggregate(&self, name: &crate::kernel::BindingName) -> bool {
        self.0.aggregates.contains(name)
    }

    /// Whether `name` is a global or static object of any type: a scalar,
    /// an array, a struct, or an array of structs.
    pub fn declares(&self, name: &crate::kernel::BindingName) -> bool {
        self.0.objects.contains_key(name)
            || self.0.array_elements.contains_key(name)
            || self.0.aggregates.contains(name)
    }
}

/// The globals with external linkage a program's definitions declare, which
/// have one type throughout the program.
#[derive(Clone, Default)]
pub struct LinkedGlobals {
    globals: DeclarationMap<CGlobal>,
    arrays: DeclarationMap<CGlobalArray>,
}

impl LinkedGlobals {
    pub fn of<'a>(definitions: impl IntoIterator<Item = &'a ImportedFunction>) -> Self {
        let mut linked = Self::default();
        for definition in definitions {
            for (name, global) in &definition.globals {
                if !global.is_file_static() && !linked.globals.contains_key(name) {
                    linked.globals.insert(name.clone(), global.clone());
                }
            }
            for (name, array) in &definition.global_arrays {
                if !array.is_file_static() && !linked.arrays.contains_key(name) {
                    linked.arrays.insert(name.clone(), array.clone());
                }
            }
        }
        linked
    }
}

impl ImportedFunction {
    pub fn program_entry_state(&self) -> Option<&crate::kernel::ExecutionState> {
        self.program_entry_state.as_deref()
    }

    /// Install only the state computed by the kernel from the linked definitions.
    pub fn initialize_program_storage(
        &mut self,
        functions: Vec<crate::kernel::ProgramFunction>,
    ) -> Option<()> {
        let state = crate::kernel::initialize_program_program_storage(functions)?;
        self.program_entry_state = Some(std::sync::Arc::new(state));
        Some(())
    }

    pub fn set_callee_static_storage(&mut self, storage: Vec<crate::kernel::ProgramFunction>) {
        self.callee_static_storage = storage;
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
    pub fn with_linked_globals(mut self, globals: &LinkedGlobals) -> Self {
        self.globals = globals.globals.clone();
        self.global_arrays = globals.arrays.clone();
        self.index_storage_types()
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
            if parameter.interface_type.is_pointer()
                && let Some(layout) = parameter
                    .struct_name
                    .as_ref()
                    .and_then(|name| layouts.get(name))
            {
                parameter.pointee_struct_layout = Some(layout.clone());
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

    /// The interface function this function implements, when it is a crate
    /// trait method's implementation.
    pub fn trait_interface(&self) -> Option<&str> {
        self.trait_interface.as_deref()
    }

    /// An instance of the generic function `generic`.
    pub(crate) fn with_generic_instance(mut self, generic: Option<String>) -> Self {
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
        alias.return_struct_name = self.return_struct_name.clone();
        alias.return_pointer_struct_name = self.return_pointer_struct_name.clone();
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
            return_struct_name: None,
            aggregate_return_mode: crate::kernel::AggregateReturnMode::Copy,
            return_pointer_struct_name: None,
            source_name: name.clone(),
            name,
            interface_only: false,
            inline_body: false,
            requires_read_only_contract: false,
            requires_nonthrowing_contract: false,
            positional_parameters: false,
            closure_captures: 0,
            trait_interface: None,
            generic_instance: None,
            rust_destructor: None,
            cpp_virtual: false,
            receiver_calls: Vec::new(),
            program_entry_state: None,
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
            local_struct_pointers: BTreeMap::new(),
            local_struct_values: BTreeMap::new(),
            step_pointee_layouts: BTreeMap::new(),
            local_references: BTreeSet::new(),
            local_pointers: BTreeSet::new(),
            file_literals: Default::default(),
            string_literals: Vec::new(),
            loop_iterators: Vec::new(),
            body_end_scope: None,
            parameter_scope: None,
            // A function made from its signature binds no locals; a front end
            // that lowers a body records the ones it binds by spelling.
            spelled_local_types: Some(Default::default()),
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
        self.return_struct_name.as_deref()
    }

    pub fn return_pointer_struct_name(&self) -> Option<&str> {
        self.return_pointer_struct_name.as_deref()
    }

    pub fn body(&self) -> &CStatement {
        &self.body
    }

    pub(crate) fn with_prelowered_kernel_function(
        mut self,
        function: crate::kernel::ProgramFunction,
    ) -> Self {
        // A front end that lowers its own body, as Rust's does, declares its
        // locals there; a sidecar comparison doing arithmetic on a pointer
        // one keeps its C meaning, as a C function's does.
        if self.local_pointers.is_empty() {
            self.local_pointers = declared_pointer_locals(function.body());
        }
        self.prelowered_kernel_function = Some(function);
        self
    }

    pub fn prelowered_kernel_function(&self) -> Option<&crate::kernel::ProgramFunction> {
        self.prelowered_kernel_function.as_ref()
    }

    /// Whether `self` and `other` are the same definition apart from how
    /// their callers use them: whether a caller observes a call inside an
    /// expression, which requires a read-only contract.
    pub(crate) fn same_definition_apart_from_uses(&self, other: &Self) -> bool {
        let mut other = other.clone();
        other.requires_read_only_contract = self.requires_read_only_contract;
        other.cpp_virtual = self.cpp_virtual;
        other.cpp_overload_paths = self.cpp_overload_paths.clone();
        other.cpp_source_signature = self.cpp_source_signature.clone();
        *self == other
    }

    /// Whether `self` and `other` declare the same interface: what a call
    /// through either binds, whatever each names its parameters. Two
    /// translation units of one project may each declare a function in
    /// their own words.
    pub(crate) fn declares_same_interface(&self, other: &Self) -> bool {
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
            && self.return_struct_name == other.return_struct_name
            && self.aggregate_return_mode == other.aggregate_return_mode
            && self.return_pointer_struct_name == other.return_pointer_struct_name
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
                self.return_struct_name.is_some()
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

    /// The struct name of each automatic local of struct-pointer type, by its
    /// C spelling.
    pub fn local_struct_pointers(&self) -> &BTreeMap<crate::kernel::BindingName, String> {
        &self.local_struct_pointers
    }

    pub(crate) fn with_local_struct_pointers(
        mut self,
        pointers: BTreeMap<crate::kernel::BindingName, String>,
    ) -> Self {
        self.local_struct_pointers = pointers;
        self
    }

    pub(crate) fn with_local_struct_values(
        mut self,
        values: BTreeMap<crate::kernel::BindingName, String>,
    ) -> Self {
        self.local_struct_values = values;
        self
    }

    /// A foreign adapter's struct-pointer result, a C++ `Node*`: its
    /// contract reads `result->field` through the struct's layout.
    pub(crate) fn with_struct_pointer_return(mut self, name: String, layout: RecordLayout) -> Self {
        self.return_type = InterfaceType::Int32Pointer;
        self.structs.insert(name.clone(), layout);
        self.return_pointer_struct_name = Some(name);
        self
    }

    /// Preserve a foreign adapter's by-value return identity for sidecar checks.
    pub(crate) fn with_struct_return(mut self, name: String, layout: RecordLayout) -> Self {
        self.return_type = record_value_type(&layout);
        self.structs.insert(name.clone(), layout);
        self.return_struct_name = Some(name);
        self
    }

    pub(crate) fn with_aggregate_return_mode(
        mut self,
        mode: crate::kernel::AggregateReturnMode,
    ) -> Self {
        self.aggregate_return_mode = mode;
        self
    }

    pub fn local_struct_values(&self) -> &BTreeMap<crate::kernel::BindingName, String> {
        &self.local_struct_values
    }

    pub(crate) fn with_step_pointee_layouts(
        mut self,
        layouts: BTreeMap<u32, crate::kernel::AggregateLayout>,
    ) -> Self {
        self.step_pointee_layouts = layouts;
        self
    }

    /// The layout of the record result step `step`'s pointer points at.
    pub fn step_pointee_layouts(&self) -> &BTreeMap<u32, crate::kernel::AggregateLayout> {
        &self.step_pointee_layouts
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

    pub(crate) fn with_spelled_local_types(
        mut self,
        types: BTreeMap<String, crate::kernel::ProgramType>,
    ) -> Self {
        self.spelled_local_types = Some(std::sync::Arc::new(types));
        self
    }

    /// The declared type of each local bound by its spelling alone; see the
    /// field.
    pub fn spelled_local_types(&self) -> Option<&BTreeMap<String, crate::kernel::ProgramType>> {
        self.spelled_local_types.as_deref()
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

    pub fn local_pointers(&self) -> &BTreeSet<crate::kernel::BindingName> {
        &self.local_pointers
    }

    pub fn string_literals(&self) -> &[CStringLiteral] {
        &self.string_literals
    }

    pub fn with_globals(mut self, globals: DeclarationMap<CGlobal>) -> Self {
        self.globals = globals;
        self.index_storage_types()
    }

    pub fn with_global_arrays(mut self, global_arrays: DeclarationMap<CGlobalArray>) -> Self {
        self.global_arrays = global_arrays;
        self.index_storage_types()
    }

    pub fn with_global_aggregates(
        mut self,
        global_aggregates: DeclarationMap<CGlobalAggregate>,
    ) -> Self {
        self.global_aggregates = global_aggregates;
        self
    }

    pub fn with_global_aggregate_arrays(
        mut self,
        global_aggregate_arrays: DeclarationMap<CGlobalAggregateArray>,
    ) -> Self {
        self.global_aggregate_arrays = global_aggregate_arrays;
        self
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
    pub(crate) fn index_embedded_structs(
        fields: &BTreeMap<String, RecordField>,
    ) -> BTreeMap<(u32, String), String> {
        let mut embedded = BTreeMap::new();
        for (name, field) in fields {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(nominal) = field.struct_name.as_ref().filter(|_| {
                field.interface_type == InterfaceType::Int32
                    && field.array_element_width.is_none()
                    && field.union_name.is_none()
            }) {
                embedded.insert((field.offset_bytes(), nominal.clone()), name.clone());
            }
        }
        embedded
    }

    pub fn embedded_struct_field(&self, offset: u32, target: &str) -> Option<&str> {
        crate::instrumentation::record_deterministic_work(1);
        self.embedded_structs
            .get(&(offset, target.to_string()))
            .map(String::as_str)
    }

    /// The struct's class for the strict-aliasing check, when it has one
    /// (`design/effective-types.md`).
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
            fields
                .into_iter()
                .map(|(name, kind, offset, width)| (name, kind, None, offset, width))
                .collect(),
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
            .filter(|field| field.interface_type.is_pointer())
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
        fields: Vec<(String, InterfaceType, Option<String>)>,
        alignment_bytes: u32,
    ) -> Result<Self, String> {
        if alignment_bytes == 0 || !alignment_bytes.is_power_of_two() {
            return Err("symbolic struct layout has invalid alignment".into());
        }
        let layout = crate::kernel::SymbolicLayoutName::intern(
            name,
            fields
                .iter()
                .map(|(field, interface_type, _)| (field.clone(), interface_type.to_kernel_type()))
                .collect(),
        );
        let mut result = Self {
            embedded_structs: BTreeMap::new(),
            fields: BTreeMap::new(),
            aggregate_fields: Vec::with_capacity(fields.len()),
            aggregate_unions: Vec::new(),
            bit_field_bytes: None,
            size: crate::kernel::LayoutSize::Of(layout),
            alignment_bytes,
            class: None,
        };
        for (index, (field, interface_type, struct_name)) in fields.into_iter().enumerate() {
            Self::validate_symbolic_field(&field, interface_type)?;
            let offset = crate::kernel::LayoutOffset::Field(layout, index as u32);
            result.insert_symbolic_field(field, interface_type, struct_name, offset)?;
        }
        Ok(result)
    }

    fn validate_symbolic_field(field: &str, interface_type: InterfaceType) -> Result<(), String> {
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
                | InterfaceType::Int32Pointer
                | InterfaceType::UInt8Pointer
                | InterfaceType::UInt16Pointer
                | InterfaceType::UInt32Pointer
        ) {
            return Err(format!(
                "symbolic struct field `{field}` has unsupported type"
            ));
        }
        Ok(())
    }

    fn insert_symbolic_field(
        &mut self,
        field: String,
        interface_type: InterfaceType,
        struct_name: Option<String>,
        offset: crate::kernel::LayoutOffset,
    ) -> Result<(), String> {
        let record_field = RecordField {
            interface_type,
            long_double: false,
            pointee_constant: false,
            struct_name,
            enum_name: None,
            union_name: None,
            function_pointer_signature: None,
            array_element_width: None,
            array_shape: None,
            offset,
            byte_width: crate::kernel::AccessExtent::of_type(interface_type.to_kernel_type())
                .bytes()
                .unwrap_or(0),
            boxed: None,
        };
        if self.fields.insert(field.clone(), record_field).is_some() {
            return Err(format!("duplicate symbolic struct field `{field}`"));
        }
        self.aggregate_fields.push(RecordScalarField {
            pointee_constant: false,
            name: field,
            offset,
            interface_type,
        });
        Ok(())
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
        prefix: Vec<(String, InterfaceType, Option<String>, u32, u32)>,
        suffix: Vec<(String, InterfaceType, Option<String>)>,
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
        let embedded = |struct_name: &Option<String>, interface_type: InterfaceType| {
            struct_name.is_some() && interface_type != InterfaceType::Int32Pointer
        };
        let mut fields = prefix
            .iter()
            .map(|(field, interface_type, struct_name, offset, width)| {
                crate::kernel::SymbolicField {
                    name: field.clone(),
                    field_type: (!embedded(struct_name, *interface_type))
                        .then(|| interface_type.to_kernel_type()),
                    extent: crate::kernel::AccessExtent::Bytes(*width),
                    fixed_offset: Some(*offset),
                }
            })
            .collect::<Vec<_>>();
        for (field, interface_type, _) in &suffix {
            Self::validate_symbolic_field(field, *interface_type)?;
            fields.push(crate::kernel::SymbolicField::placed(
                field.clone(),
                interface_type.to_kernel_type(),
            ));
        }
        let symbolic =
            crate::kernel::SymbolicLayoutName::intern_fields(name, fields, reserved_prefix);
        let first = prefix.len();
        for (index, (field, interface_type, struct_name)) in suffix.into_iter().enumerate() {
            let offset = crate::kernel::LayoutOffset::Field(symbolic, (first + index) as u32);
            layout.insert_symbolic_field(field, interface_type, struct_name, offset)?;
        }
        layout.size = crate::kernel::LayoutSize::Of(symbolic);
        Ok(layout)
    }

    pub(crate) fn from_explicit_fields_with_structs(
        fields: Vec<(String, InterfaceType, Option<String>, u32, u32)>,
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
        for (name, interface_type, struct_name, offset_bytes, byte_width) in fields {
            // A pointer field's struct name is its pointee's, as a C
            // `struct node *next` field's is: it embeds nothing, so the
            // pointee may be this struct itself.
            let nested = struct_name
                .as_ref()
                .filter(|_| interface_type != InterfaceType::Int32Pointer)
                .map(|name| {
                    structs
                        .get(name)
                        .ok_or_else(|| format!("unknown explicit embedded struct `{name}`"))
                })
                .transpose()?;
            let (expected_width, expected_alignment) = if let Some(layout) = nested {
                if interface_type != InterfaceType::Int32 || !layout.aggregate_unions.is_empty() {
                    return Err(format!(
                        "explicit embedded struct field `{name}` has unsupported storage"
                    ));
                }
                (layout.size_bytes(), layout.alignment_bytes)
            } else {
                match interface_type {
                    InterfaceType::Int32Array(length) | InterfaceType::UInt32Array(length) => (
                        length
                            .checked_mul(4)
                            .filter(|width| *width <= i32::MAX as u32)
                            .ok_or_else(|| {
                                format!(
                                    "explicit struct field `{name}` array exceeds modeled storage"
                                )
                            })?,
                        4,
                    ),
                    InterfaceType::UInt8Array(length) if length <= i32::MAX as u32 => (length, 1),
                    InterfaceType::UInt8 => (1, 1),
                    InterfaceType::Int64(_) | InterfaceType::UInt64(_) => (8, 8),
                    InterfaceType::UInt16 => (2, 2),
                    InterfaceType::Int32 | InterfaceType::UInt32 => (4, 4),
                    // A value of an abstract type parameter, a generic Rust
                    // struct's field, at its model width.
                    InterfaceType::Parameter(_) => (
                        crate::kernel::ABSTRACT_VALUE_WIDTH,
                        crate::kernel::ABSTRACT_VALUE_WIDTH,
                    ),
                    InterfaceType::Int32Pointer
                    | InterfaceType::UInt8Pointer
                    | InterfaceType::UInt16Pointer
                    | InterfaceType::UInt32Pointer => (8, 8),
                    _ => {
                        return Err(format!(
                            "explicit struct field `{name}` has unsupported type"
                        ));
                    }
                }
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
                        struct_name,
                        enum_name: None,
                        union_name: None,
                        function_pointer_signature: None,
                        array_element_width: match interface_type {
                            InterfaceType::Int32Array(_) | InterfaceType::UInt32Array(_) => Some(4),
                            InterfaceType::UInt8Array(_) => Some(1),
                            _ => None,
                        },
                        array_shape: match interface_type {
                            InterfaceType::Int32Array(n)
                            | InterfaceType::UInt32Array(n)
                            | InterfaceType::UInt8Array(n) => Some(vec![n]),
                            _ => None,
                        },
                        offset: offset_bytes.into(),
                        byte_width,
                        boxed: None,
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
            embedded_structs: Self::index_embedded_structs(&named_fields),
            fields: named_fields,
            aggregate_fields,
            aggregate_unions: Vec::new(),
            bit_field_bytes: None,
            size: size_bytes.into(),
            alignment_bytes,
            class: None,
        })
    }

    /// The fields in declaration order: by offset, a fixed prefix's before
    /// the fields at `offsetof` terms, which follow their layout's order.
    pub fn fields_in_order(&self) -> Vec<(&str, &RecordField)> {
        let mut fields = self
            .fields
            .iter()
            .map(|(name, field)| (name.as_str(), field))
            .collect::<Vec<_>>();
        fields.sort_by_key(|(name, field)| {
            (
                match field.offset {
                    crate::kernel::LayoutOffset::Bytes(bytes) => (0, bytes),
                    crate::kernel::LayoutOffset::Field(_, index) => (1, index),
                },
                *name,
            )
        });
        fields
    }

    /// The layout with Rust field `field` marked as holding a box, or an
    /// option of one ([`RecordField::boxed`]).
    pub(crate) fn with_boxed_field(mut self, field: &str, boxed: BoxedField) -> Self {
        if let Some(record_field) = self.fields.get_mut(field) {
            record_field.boxed = Some(boxed);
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
                    .with_array_shape(
                        self.fields
                            .get(&field.name)
                            .and_then(|declared| declared.array_shape()),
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
    pub fn typed_leaf_fields(&self) -> impl Iterator<Item = (&str, u32, InterfaceType)> {
        self.aggregate_fields.iter().map(|field| {
            (
                field.name.as_str(),
                field.offset_bytes(),
                field.interface_type,
            )
        })
    }

    /// Each scalar leaf of the struct with its byte offset, embedded struct
    /// fields flattened to qualified paths such as `inner.count`.
    pub fn leaf_field_offsets(&self) -> impl Iterator<Item = (&str, u32)> {
        self.aggregate_fields
            .iter()
            .map(|field| (field.name.as_str(), field.offset_bytes()))
    }
}

impl RecordField {
    /// The box this Rust field holds, or the option of one.
    pub fn boxed(&self) -> Option<&BoxedField> {
        self.boxed.as_ref()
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
        self.struct_name.as_deref()
    }

    pub fn enum_name(&self) -> Option<&str> {
        self.enum_name.as_deref()
    }

    pub fn union_name(&self) -> Option<&str> {
        self.union_name.as_deref()
    }

    pub fn function_pointer_signature(&self) -> Option<&CallbackInterface> {
        self.function_pointer_signature.as_ref()
    }

    pub fn array_element_width(&self) -> Option<u32> {
        self.array_element_width
    }

    pub fn array_shape(&self) -> Option<&[u32]> {
        self.array_shape.as_deref()
    }

    pub fn byte_width(&self) -> u32 {
        self.byte_width
    }
}

impl ImportedParameter {
    /// Retain a declared pointer's nominal pointee for source presentation.
    pub fn with_pointee_struct_layout(mut self, name: String, layout: RecordLayout) -> Self {
        assert!(self.interface_type.is_pointer());
        self.struct_name = Some(name);
        self.pointee_struct_layout = Some(layout);
        self
    }

    pub fn with_fixed_reference_bounds(
        mut self,
        bytes: impl Into<crate::kernel::LayoutSize>,
    ) -> Self {
        self.fixed_reference_bounds = Some(bytes.into());
        self
    }

    pub fn with_struct_value(mut self, name: String, layout: RecordLayout) -> Self {
        self.interface_type = record_value_type(&layout);
        self.struct_name = Some(name);
        self.struct_layout = Some(layout);
        self
    }

    /// A function-pointer parameter, typed by its signature.
    pub(crate) fn function_pointer(
        name: impl Into<crate::kernel::BindingName>,
        signature: CallbackInterface,
    ) -> Self {
        let mut parameter = Self::from_binding(signature.pointer_type(), name, None);
        parameter.function_pointer_signature = Some(signature);
        parameter
    }

    pub fn from_binding(
        interface_type: InterfaceType,
        name: impl Into<crate::kernel::BindingName>,
        struct_name: Option<String>,
    ) -> Self {
        Self {
            interface_type,
            name: name.into(),
            volatile: false,
            pointee_volatile: false,
            constant: false,
            pointee_constant: false,
            reference: false,
            struct_name,
            union_name: None,
            struct_layout: None,
            pointee_struct_layout: None,
            function_pointer_signature: None,
            array_element_width: None,
            pointee_struct_class: None,
            fixed_reference_bounds: None,
        }
    }

    pub fn new(interface_type: InterfaceType, name: String, struct_name: Option<String>) -> Self {
        Self::from_binding(interface_type, name, struct_name)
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
        self.struct_name.as_deref()
    }

    pub fn union_name(&self) -> Option<&str> {
        self.union_name.as_deref()
    }

    pub fn struct_layout(&self) -> Option<&RecordLayout> {
        self.struct_layout.as_ref()
    }

    pub fn pointee_struct_layout(&self) -> Option<&RecordLayout> {
        self.pointee_struct_layout.as_ref()
    }

    pub fn array_element_width(&self) -> Option<u32> {
        self.array_element_width
    }

    pub fn function_pointer_signature(&self) -> Option<&CallbackInterface> {
        self.function_pointer_signature.as_ref()
    }

    pub fn is_struct_value(&self) -> bool {
        // A symbolic struct's value is an object of its `sizeof`, typed by
        // its layout's value type (`record_value_type`).
        self.struct_name.is_some()
            && matches!(
                self.interface_type,
                InterfaceType::UInt8Array(_) | InterfaceType::Parameter(_)
            )
    }
}

impl InterfaceType {
    pub fn is_non_pointer_array(self) -> bool {
        !matches!(self, Self::PointerArray(..)) && self.array_length().is_some()
    }

    /// The length of an array type; `None` for any other type.
    pub fn array_length(self) -> Option<u32> {
        self.to_kernel_type()
            .array_elements()
            .map(|(_, length)| length)
    }

    /// Field representations shared by the C and Click struct-by-value rules.
    pub fn is_common_by_value_field(self) -> bool {
        super::c::syntax::is_non_bool_integer_type(self)
            || matches!(
                self,
                Self::Float32
                    | Self::Float64
                    | Self::Int32Array(_)
                    | Self::UInt32Array(_)
                    | Self::Int128Array(_)
                    | Self::Int64Array(_, _)
                    | Self::UInt128Array(_)
                    | Self::UInt64Array(_, _)
                    | Self::CharArray(_, _)
                    | Self::UInt8Array(_)
                    | Self::Float32Array(_)
                    | Self::Float64Array(_)
                    | Self::Int32Pointer
                    | Self::CharPointer(_)
                    | Self::UInt8Pointer
                    | Self::UInt32Pointer
                    | Self::Float32Pointer
                    | Self::Float64Pointer
                    | Self::Int32PointerPointer
                    | Self::CharPointerPointer(_)
                    | Self::UInt8PointerPointer
                    | Self::Float32PointerPointer
                    | Self::Float64PointerPointer
                    | Self::FunctionPointer(_)
            )
    }

    /// A pointer to a numeric pointer, excluding void ** and arrays.
    pub(crate) fn is_numeric_pointer_pointer(self) -> bool {
        matches!(
            self,
            Self::Int8PointerPointer
                | Self::Int16PointerPointer
                | Self::UInt16PointerPointer
                | Self::Int32PointerPointer
                | Self::CharPointerPointer(_)
                | Self::UInt8PointerPointer
                | Self::UInt32PointerPointer
                | Self::Int128PointerPointer
                | Self::Int64PointerPointer(_)
                | Self::UInt128PointerPointer
                | Self::UInt64PointerPointer(_)
                | Self::Float32PointerPointer
                | Self::Float64PointerPointer
        )
    }

    /// The integer and character base types accepted in Click pointer declarations.
    fn is_click_pointer_base(self) -> bool {
        super::c::syntax::is_non_bool_integer_type(self)
            || matches!(self, Self::Int128 | Self::UInt128)
    }

    /// A Click integer or character type, or a single pointer to one.
    pub fn is_click_pointer_element(self) -> bool {
        self.is_click_pointer_base()
            || (self.is_pointer() && self.pointee_type().is_some_and(Self::is_click_pointer_base))
    }

    /// Integer types used by C and Click arithmetic conversions, including
    /// bool and plain char. These conversions exclude 128-bit integers.
    pub fn is_c_integer(self) -> bool {
        self == Self::Bool || super::c::syntax::is_non_bool_integer_type(self)
    }

    pub fn is_c_arithmetic(self) -> bool {
        self.is_c_integer() || matches!(self, Self::Float32 | Self::Float64)
    }

    pub fn is_pointer(self) -> bool {
        self.is_numeric_pointer_pointer()
            || matches!(
                self,
                Self::VoidPointer
                    | Self::VoidPointerPointer
                    | Self::Pointer
                    | Self::Int32Pointer
                    | Self::Int8Pointer
                    | Self::Int16Pointer
                    | Self::UInt16Pointer
                    | Self::CharPointer(_)
                    | Self::UInt8Pointer
                    | Self::UInt32Pointer
                    | Self::Int128Pointer
                    | Self::Int64Pointer(_)
                    | Self::UInt128Pointer
                    | Self::UInt64Pointer(_)
                    | Self::Float32Pointer
                    | Self::Float64Pointer
                    | Self::FunctionPointer(_)
            )
    }

    pub fn is_object_pointer(self) -> bool {
        self.is_pointer() && !matches!(self, Self::FunctionPointer(_))
    }

    pub fn pointee_type(self) -> Option<Self> {
        match self {
            Self::Parameter(_) => None,
            Self::ParameterPointer(parameter) => Some(Self::Parameter(parameter)),
            Self::Int128 | Self::UInt128 => None,
            Self::CharPointer(plain) | Self::CharArray(plain, _) => Some(Self::Char(plain)),
            Self::Int8Pointer | Self::Int8Array(_) => Some(Self::Int8),
            Self::Int16Pointer | Self::Int16Array(_) => Some(Self::Int16),
            Self::Int32Pointer | Self::Int32Array(_) => Some(Self::Int32),
            Self::UInt8Pointer | Self::UInt8Array(_) => Some(Self::UInt8),
            Self::UInt16Pointer | Self::UInt16Array(_) => Some(Self::UInt16),
            Self::UInt32Pointer | Self::UInt32Array(_) => Some(Self::UInt32),
            Self::Int64Pointer(rank) | Self::Int64Array(rank, _) => Some(Self::Int64(rank)),
            Self::Int128Pointer | Self::Int128Array(_) => Some(Self::Int128),
            Self::UInt64Pointer(rank) | Self::UInt64Array(rank, _) => Some(Self::UInt64(rank)),
            Self::UInt128Pointer | Self::UInt128Array(_) => Some(Self::UInt128),
            Self::Float32Pointer | Self::Float32Array(_) => Some(Self::Float32),
            Self::Float64Pointer | Self::Float64Array(_) => Some(Self::Float64),
            Self::PointerArray(element, rank, _) => Some(pointer_array_element_type(element, rank)),
            // A slice is no thin pointer: its element is read through its
            // data pointer, `s.as_ptr()`.
            Self::Slice(_) => None,
            Self::Int8PointerPointer => Some(Self::Int8Pointer),
            Self::Int16PointerPointer => Some(Self::Int16Pointer),
            Self::UInt16PointerPointer => Some(Self::UInt16Pointer),
            Self::Int32PointerPointer => Some(Self::Int32Pointer),
            Self::CharPointerPointer(plain) => Some(Self::CharPointer(plain)),
            Self::UInt8PointerPointer => Some(Self::UInt8Pointer),
            Self::UInt32PointerPointer => Some(Self::UInt32Pointer),
            Self::Int64PointerPointer(rank) => Some(Self::Int64Pointer(rank)),
            Self::Int128PointerPointer => Some(Self::Int128Pointer),
            Self::UInt64PointerPointer(rank) => Some(Self::UInt64Pointer(rank)),
            Self::UInt128PointerPointer => Some(Self::UInt128Pointer),
            Self::Float32PointerPointer => Some(Self::Float32Pointer),
            Self::Float64PointerPointer => Some(Self::Float64Pointer),
            Self::VoidPointerPointer => Some(Self::VoidPointer),
            Self::Int8 => None,
            Self::Void
            | Self::VoidPointer
            | Self::Pointer
            | Self::Bool
            | Self::Int16
            | Self::Int32
            | Self::Char(_)
            | Self::UInt8
            | Self::UInt16
            | Self::UInt32
            | Self::Int64(_)
            | Self::UInt64(_)
            | Self::Float32
            | Self::Float64
            | Self::FunctionPointer(_) => None,
        }
    }

    pub fn pointer_type(self) -> Option<Self> {
        Some(match self {
            Self::Parameter(parameter) => Self::ParameterPointer(parameter),
            Self::ParameterPointer(_) => return None,
            Self::Int8 => Self::Int8Pointer,
            Self::Int16 => Self::Int16Pointer,
            Self::Int32 => Self::Int32Pointer,
            Self::Char(plain) => Self::CharPointer(plain),
            Self::UInt8 => Self::UInt8Pointer,
            Self::UInt16 => Self::UInt16Pointer,
            Self::UInt32 => Self::UInt32Pointer,
            Self::Int64(rank) => Self::Int64Pointer(rank),
            Self::Int128 => Self::Int128Pointer,
            Self::UInt64(rank) => Self::UInt64Pointer(rank),
            Self::UInt128 => Self::UInt128Pointer,
            Self::Float32 => Self::Float32Pointer,
            Self::Float64 => Self::Float64Pointer,
            Self::Int8Pointer => Self::Int8PointerPointer,
            Self::Int16Pointer => Self::Int16PointerPointer,
            Self::UInt16Pointer => Self::UInt16PointerPointer,
            Self::Int32Pointer => Self::Int32PointerPointer,
            Self::CharPointer(plain) => Self::CharPointerPointer(plain),
            Self::UInt8Pointer => Self::UInt8PointerPointer,
            Self::UInt32Pointer => Self::UInt32PointerPointer,
            Self::Int64Pointer(rank) => Self::Int64PointerPointer(rank),
            Self::Int128Pointer => Self::Int128PointerPointer,
            Self::UInt64Pointer(rank) => Self::UInt64PointerPointer(rank),
            Self::UInt128Pointer => Self::UInt128PointerPointer,
            Self::Float32Pointer => Self::Float32PointerPointer,
            Self::Float64Pointer => Self::Float64PointerPointer,
            Self::VoidPointer => Self::VoidPointerPointer,
            Self::Int8PointerPointer | Self::Int8Array(_) => return None,
            Self::Void
            | Self::VoidPointerPointer
            | Self::Pointer
            | Self::Bool
            | Self::Int16PointerPointer
            | Self::UInt16PointerPointer
            | Self::Int32PointerPointer
            | Self::CharPointerPointer(_)
            | Self::UInt8PointerPointer
            | Self::UInt32PointerPointer
            | Self::Int128PointerPointer
            | Self::Int64PointerPointer(_)
            | Self::UInt128PointerPointer
            | Self::UInt64PointerPointer(_)
            | Self::Float32PointerPointer
            | Self::Float64PointerPointer
            | Self::FunctionPointer(_)
            | Self::Int32Array(_)
            | Self::CharArray(_, _)
            | Self::UInt8Array(_)
            | Self::Int16Array(_)
            | Self::UInt16Array(_)
            | Self::UInt32Array(_)
            | Self::Int128Array(_)
            | Self::Int64Array(_, _)
            | Self::UInt128Array(_)
            | Self::UInt64Array(_, _)
            | Self::Float32Array(_)
            | Self::Float64Array(_) => return None,
            Self::PointerArray(_, _, _) | Self::Slice(_) => return None,
        })
    }

    /// The kernel type of a pointer to a byte type (`uint8` or `int8`).
    pub(super) fn pointer_kernel_type(self) -> crate::kernel::ProgramType {
        match self {
            Self::Int8 => crate::kernel::ProgramType::Int8Pointer,
            _ => crate::kernel::ProgramType::UInt8Pointer,
        }
    }

    /// The kernel type of a value of this C type. Plain `char` types take
    /// the representation of their target's [`PlainChar::byte_type`], so
    /// this mapping needs no target of its own.
    pub fn to_kernel_type(self) -> crate::kernel::ProgramType {
        match self {
            Self::Parameter(name) => crate::kernel::ProgramType::Parameter(name),
            Self::ParameterPointer(name) => {
                crate::kernel::ProgramType::PointerTo(crate::kernel::Pointee::Parameter(name))
            }
            Self::Void => crate::kernel::ProgramType::Void,
            Self::Bool => crate::kernel::ProgramType::Bool,
            Self::VoidPointer => crate::kernel::ProgramType::VoidPointer,
            Self::VoidPointerPointer => crate::kernel::ProgramType::VoidPointerPointer,
            Self::Pointer => crate::kernel::ProgramType::OpaquePointer,
            Self::Int8 => crate::kernel::ProgramType::Int8,
            Self::Int16 => crate::kernel::ProgramType::Int16,
            Self::Int32 => crate::kernel::ProgramType::Int32,
            Self::Char(plain) => plain.byte_type().to_kernel_type(),
            Self::UInt8 => crate::kernel::ProgramType::UInt8,
            Self::UInt16 => crate::kernel::ProgramType::UInt16,
            Self::UInt32 => crate::kernel::ProgramType::UInt32,
            Self::Int64(_) => crate::kernel::ProgramType::Int64,
            Self::UInt64(_) => crate::kernel::ProgramType::UInt64,
            Self::Int128 => crate::kernel::ProgramType::Int128,
            Self::UInt128 => crate::kernel::ProgramType::UInt128,
            Self::Float32 => crate::kernel::ProgramType::Float32,
            Self::Float64 => crate::kernel::ProgramType::Float64,
            Self::Int32Pointer => crate::kernel::ProgramType::Int32Pointer,
            Self::Int8Pointer => crate::kernel::ProgramType::Int8Pointer,
            Self::Int16Pointer => crate::kernel::ProgramType::Int16Pointer,
            Self::UInt16Pointer => crate::kernel::ProgramType::UInt16Pointer,
            Self::CharPointer(plain) => plain.byte_type().pointer_kernel_type(),
            Self::UInt8Pointer => crate::kernel::ProgramType::UInt8Pointer,
            Self::UInt32Pointer => crate::kernel::ProgramType::UInt32Pointer,
            Self::Int64Pointer(_) => crate::kernel::ProgramType::Int64Pointer,
            Self::Int128Pointer => crate::kernel::ProgramType::Int128Pointer,
            Self::UInt64Pointer(_) => crate::kernel::ProgramType::UInt64Pointer,
            Self::UInt128Pointer => crate::kernel::ProgramType::UInt128Pointer,
            Self::Float32Pointer => crate::kernel::ProgramType::Float32Pointer,
            Self::Float64Pointer => crate::kernel::ProgramType::Float64Pointer,
            Self::Int8PointerPointer => crate::kernel::ProgramType::Int8PointerPointer,
            Self::Int16PointerPointer => crate::kernel::ProgramType::Int16PointerPointer,
            Self::UInt16PointerPointer => crate::kernel::ProgramType::UInt16PointerPointer,
            Self::Int32PointerPointer => crate::kernel::ProgramType::Int32PointerPointer,
            Self::CharPointerPointer(PlainChar::Unsigned) => {
                crate::kernel::ProgramType::UInt8PointerPointer
            }
            Self::CharPointerPointer(PlainChar::Signed) => {
                crate::kernel::ProgramType::Int8PointerPointer
            }
            Self::UInt8PointerPointer => crate::kernel::ProgramType::UInt8PointerPointer,
            Self::UInt32PointerPointer => crate::kernel::ProgramType::UInt32PointerPointer,
            Self::Int64PointerPointer(_) => crate::kernel::ProgramType::Int64PointerPointer,
            Self::Int128PointerPointer => crate::kernel::ProgramType::Int128PointerPointer,
            Self::UInt64PointerPointer(_) => crate::kernel::ProgramType::UInt64PointerPointer,
            Self::UInt128PointerPointer => crate::kernel::ProgramType::UInt128PointerPointer,
            Self::Float32PointerPointer => crate::kernel::ProgramType::Float32PointerPointer,
            Self::Float64PointerPointer => crate::kernel::ProgramType::Float64PointerPointer,
            Self::FunctionPointer(signature) => {
                crate::kernel::ProgramType::FunctionPointer(signature)
            }
            Self::Int32Array(length) => crate::kernel::ProgramType::Array(ArrayCell::Int32, length),
            Self::CharArray(PlainChar::Unsigned, length) => {
                crate::kernel::ProgramType::Array(ArrayCell::UInt8, length)
            }
            Self::CharArray(PlainChar::Signed, length) => {
                crate::kernel::ProgramType::Array(ArrayCell::Int8, length)
            }
            Self::UInt8Array(length) => crate::kernel::ProgramType::Array(ArrayCell::UInt8, length),
            Self::Int8Array(length) => crate::kernel::ProgramType::Array(ArrayCell::Int8, length),
            Self::Int16Array(length) => crate::kernel::ProgramType::Array(ArrayCell::Int16, length),
            Self::UInt16Array(length) => {
                crate::kernel::ProgramType::Array(ArrayCell::UInt16, length)
            }
            Self::UInt32Array(length) => {
                crate::kernel::ProgramType::Array(ArrayCell::UInt32, length)
            }
            Self::Int64Array(_, length) => {
                crate::kernel::ProgramType::Array(ArrayCell::Int64, length)
            }
            Self::Int128Array(length) => {
                crate::kernel::ProgramType::Array(ArrayCell::Int128, length)
            }
            Self::UInt64Array(_, length) => {
                crate::kernel::ProgramType::Array(ArrayCell::UInt64, length)
            }
            Self::UInt128Array(length) => {
                crate::kernel::ProgramType::Array(ArrayCell::UInt128, length)
            }
            Self::Float32Array(length) => {
                crate::kernel::ProgramType::Array(ArrayCell::Float32, length)
            }
            Self::Float64Array(length) => {
                crate::kernel::ProgramType::Array(ArrayCell::Float64, length)
            }
            Self::PointerArray(element, _, length) => {
                crate::kernel::ProgramType::Array(ArrayCell::Pointer(element), length)
            }
            Self::Slice(element) => crate::kernel::ProgramType::SlicePointer(element),
        }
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

pub(super) fn pointer_array_element_type(
    element: crate::kernel::PointerArrayElement,
    rank: LongRank,
) -> InterfaceType {
    use crate::kernel::PointerArrayElement as Element;
    match element {
        Element::Void => InterfaceType::VoidPointer,
        Element::UnsignedPlainChar => InterfaceType::CharPointer(PlainChar::Unsigned),
        Element::SignedPlainChar => InterfaceType::CharPointer(PlainChar::Signed),
        Element::UnsignedPlainCharPointer => InterfaceType::CharPointerPointer(PlainChar::Unsigned),
        Element::SignedPlainCharPointer => InterfaceType::CharPointerPointer(PlainChar::Signed),
        Element::Int8 => InterfaceType::Int8Pointer,
        Element::Int16 => InterfaceType::Int16Pointer,
        Element::Int32 => InterfaceType::Int32Pointer,
        Element::UInt8 => InterfaceType::UInt8Pointer,
        Element::UInt16 => InterfaceType::UInt16Pointer,
        Element::UInt32 => InterfaceType::UInt32Pointer,
        Element::Int64 => InterfaceType::Int64Pointer(rank),
        Element::Int128 => InterfaceType::Int128Pointer,
        Element::UInt64 => InterfaceType::UInt64Pointer(rank),
        Element::UInt128 => InterfaceType::UInt128Pointer,
        Element::Float32 => InterfaceType::Float32Pointer,
        Element::Float64 => InterfaceType::Float64Pointer,
    }
}

pub fn record_value_type(layout: &RecordLayout) -> InterfaceType {
    match layout.size {
        crate::kernel::LayoutSize::Bytes(bytes) => InterfaceType::UInt8Array(bytes),
        // A symbolic struct's value is an object of its `sizeof`.
        crate::kernel::LayoutSize::Of(symbolic) => InterfaceType::Parameter(symbolic.value_type()),
    }
}

pub(super) fn declared_pointer_locals(
    body: &crate::kernel::ProgramStatement,
) -> BTreeSet<crate::kernel::BindingName> {
    use crate::kernel::ProgramStatement;
    let mut pointers = BTreeMap::<crate::kernel::BindingName, bool>::new();
    let mut pending = vec![body];
    while let Some(statement) = pending.pop() {
        if let ProgramStatement::Declare {
            name, program_type, ..
        } = statement
        {
            let pointer = program_type.is_pointer();
            pointers
                .entry(name.binding().clone())
                .and_modify(|existing| *existing &= pointer)
                .or_insert(pointer);
        }
        crate::kernel::for_each_statement_child(statement, |child| pending.push(child));
    }
    pointers
        .into_iter()
        .filter_map(|(name, pointer)| pointer.then_some(name))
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

#[cfg(feature = "test-support")]
impl ImportedFunction {
    pub fn with_test_body(self, function: crate::kernel::ProgramFunction) -> Self {
        self.with_prelowered_kernel_function(function)
    }

    pub fn with_test_struct_return(self, name: String, layout: RecordLayout) -> Self {
        self.with_struct_return(name, layout)
    }

    pub fn with_test_local_struct_values(
        self,
        values: BTreeMap<crate::kernel::BindingName, String>,
    ) -> Self {
        self.with_local_struct_values(values)
    }
}

#[cfg(feature = "test-support")]
impl RecordLayout {
    pub fn symbolic_for_test(
        name: &str,
        fields: Vec<(String, InterfaceType, Option<String>)>,
        alignment_bytes: u32,
    ) -> Result<Self, String> {
        Self::symbolic(name, fields, alignment_bytes)
    }

    pub fn with_structs_for_test(
        fields: Vec<(String, InterfaceType, Option<String>, u32, u32)>,
        size_bytes: u32,
        alignment_bytes: u32,
        structs: &BTreeMap<String, Self>,
    ) -> Result<Self, String> {
        Self::from_explicit_fields_with_structs(fields, size_bytes, alignment_bytes, structs)
    }

    pub fn with_test_boxed_field(self, field: &str, boxed: BoxedField) -> Self {
        self.with_boxed_field(field, boxed)
    }
}

#[test]
fn interface_types_remain_compact() {
    assert!(std::mem::size_of::<InterfaceType>() <= 16);
}
