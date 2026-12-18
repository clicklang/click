//! The closed program subset of the type language. Every alternative has
//! its exact children inline. The permitted indirection depth and cell
//! kinds are consequences of the payload types.
use super::{CallbackSignature, MachineIntegerType, TypeParameterName};
use crate::kernel::primitives::{
    ABSTRACT_VALUE_WIDTH, C_POINTER_BYTE_WIDTH, WIDE_POINTER_BYTE_WIDTH,
};
use std::fmt::{self, Debug, Formatter};

#[derive(Clone, Copy, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ProgramType {
    Parameter(TypeParameterName),
    Void,
    Bool,
    Number(NumericType),
    /// A typed thin pointer. This includes C void pointers.
    PointerTo(Pointee),
    /// Click's `Pointer` carries an address and provenance. It can be
    /// converted to an object pointer but has no implicit scaling.
    OpaquePointer,
    FunctionPointer(CallbackSignature),
    Array(ArrayCell, u32),
    /// A thin pointer and a runtime count. Mutability and ownership belong
    /// to the declaration and contract.
    SlicePointer(SliceElement),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum KernelFloatType {
    Float32,
    Float64,
}

#[derive(Clone, Copy, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum NumericType {
    Integer(MachineIntegerType),
    Float(KernelFloatType),
}

/// Targets which also admit a pointer to a pointer slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ScalarPointee {
    Void,
    Number(NumericType),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Pointee {
    Object(ScalarPointee),
    Slot(ScalarPointee),
    Parameter(TypeParameterName),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ArrayCell {
    Number(NumericType),
    Pointer(PointerArrayElement),
}

/// C needs to recover plain `char` even when its program cells have the
/// same width and signedness as explicitly signed or unsigned characters.
#[derive(Clone, Copy, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum PointerArrayElement {
    Object(ScalarPointee),
    UnsignedPlainChar,
    SignedPlainChar,
    UnsignedPlainCharPointer,
    SignedPlainCharPointer,
}

/// `str` carries a UTF-8 invariant. Its thin pointer alone selects bytes.
#[derive(Clone, Copy, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum SliceElement {
    Number(NumericType),
    Str,
    Parameter(TypeParameterName),
}

// Keep the familiar constant patterns at use sites. Each is exactly the
// corresponding constructor applied to the same numeric child.
macro_rules! numeric_names {
    ($($n:ident, $ptr:ident, $slot:ident => $kind:ident($ty:ident), $text:literal;)+) => {
        #[allow(non_upper_case_globals)]
        impl NumericType {
            $(pub const $n: Self = Self::$kind($ty::$n);)+
            pub const fn name(self) -> &'static str {
                match self { $(Self::$n => $text,)+ }
            }
            const fn slice_name(self) -> &'static str {
                match self { $(Self::$n => concat!("Slice<", $text, ">"),)+ }
            }
            const fn pointer_name(self) -> &'static str {
                match self { $(Self::$n => concat!($text, "*"),)+ }
            }
            const fn slot_name(self) -> &'static str {
                match self { $(Self::$n => concat!($text, "**"),)+ }
            }
        }
        #[allow(non_upper_case_globals)]
        impl ProgramType {
            $(
                pub const $n: Self = Self::Number(NumericType::$n);
                pub const $ptr: Self = Self::PointerTo(Pointee::Object(ScalarPointee::Number(NumericType::$n)));
                pub const $slot: Self = Self::PointerTo(Pointee::Slot(ScalarPointee::Number(NumericType::$n)));
            )+
        }
        #[allow(non_upper_case_globals)]
        impl ArrayCell {
            $(pub const $n: Self = Self::Number(NumericType::$n);)+
        }
        #[allow(non_upper_case_globals)]
        impl SliceElement {
            $(pub const $n: Self = Self::Number(NumericType::$n);)+
        }
        #[allow(non_upper_case_globals)]
        impl PointerArrayElement {
            $(pub const $n: Self = Self::Object(ScalarPointee::Number(NumericType::$n));)+
        }
    }
}

numeric_names! {
    Int8, Int8Pointer, Int8PointerPointer => Integer(MachineIntegerType), "int8";
    Int16, Int16Pointer, Int16PointerPointer => Integer(MachineIntegerType), "int16";
    Int32, Int32Pointer, Int32PointerPointer => Integer(MachineIntegerType), "int32";
    UInt8, UInt8Pointer, UInt8PointerPointer => Integer(MachineIntegerType), "uint8";
    UInt16, UInt16Pointer, UInt16PointerPointer => Integer(MachineIntegerType), "uint16";
    UInt32, UInt32Pointer, UInt32PointerPointer => Integer(MachineIntegerType), "uint32";
    Int64, Int64Pointer, Int64PointerPointer => Integer(MachineIntegerType), "int64";
    UInt64, UInt64Pointer, UInt64PointerPointer => Integer(MachineIntegerType), "uint64";
    Int128, Int128Pointer, Int128PointerPointer => Integer(MachineIntegerType), "int128";
    UInt128, UInt128Pointer, UInt128PointerPointer => Integer(MachineIntegerType), "uint128";
    Float32, Float32Pointer, Float32PointerPointer => Float(KernelFloatType), "float32";
    Float64, Float64Pointer, Float64PointerPointer => Float(KernelFloatType), "float64";
}

impl MachineIntegerType {
    pub const fn name(self) -> &'static str {
        NumericType::Integer(self).name()
    }

    pub const fn program_type(self) -> ProgramType {
        ProgramType::Number(NumericType::Integer(self))
    }

    pub const fn from_program_type(ty: ProgramType) -> Option<Self> {
        match ty {
            ProgramType::Number(NumericType::Integer(format)) => Some(format),
            _ => None,
        }
    }
}

impl KernelFloatType {
    pub const fn program_type(self) -> ProgramType {
        ProgramType::Number(NumericType::Float(self))
    }

    pub const fn from_program_type(ty: ProgramType) -> Option<Self> {
        match ty {
            ProgramType::Number(NumericType::Float(format)) => Some(format),
            _ => None,
        }
    }
}

impl NumericType {
    pub const fn byte_width(self) -> u32 {
        match self {
            Self::Integer(format) => format.byte_width(),
            Self::Float(KernelFloatType::Float32) => 4,
            Self::Float(KernelFloatType::Float64) => 8,
        }
    }
}

impl ScalarPointee {
    fn pointer_name(self) -> &'static str {
        match self {
            Self::Void => "void*",
            Self::Number(n) => n.pointer_name(),
        }
    }

    fn slot_name(self) -> &'static str {
        match self {
            Self::Void => "void**",
            Self::Number(n) => n.slot_name(),
        }
    }
}

impl Pointee {
    /// The declared target, including void, independent of admissible accesses.
    pub const fn program_type(self) -> ProgramType {
        match self {
            Self::Object(ScalarPointee::Void) => ProgramType::Void,
            Self::Object(ScalarPointee::Number(n)) => ProgramType::Number(n),
            Self::Slot(object) => ProgramType::PointerTo(Self::Object(object)),
            Self::Parameter(name) => ProgramType::Parameter(name),
        }
    }
}

impl ArrayCell {
    pub const fn program_type(self) -> ProgramType {
        match self {
            Self::Number(n) => ProgramType::Number(n),
            Self::Pointer(p) => p.pointer_type(),
        }
    }

    pub fn from_program_type(ty: ProgramType) -> Option<Self> {
        match ty {
            ProgramType::Number(n) => Some(Self::Number(n)),
            _ => PointerArrayElement::from_pointer_type(ty).map(Self::Pointer),
        }
    }
}

impl PointerArrayElement {
    #[allow(non_upper_case_globals)]
    pub const Void: Self = Self::Object(ScalarPointee::Void);

    pub const fn from_pointer_type(ty: ProgramType) -> Option<Self> {
        match ty {
            ProgramType::PointerTo(Pointee::Object(p)) => Some(Self::Object(p)),
            _ => None,
        }
    }

    pub const fn pointer_type(self) -> ProgramType {
        match self {
            Self::Object(p) => ProgramType::PointerTo(Pointee::Object(p)),
            Self::UnsignedPlainChar => ProgramType::UInt8Pointer,
            Self::SignedPlainChar => ProgramType::Int8Pointer,
            Self::UnsignedPlainCharPointer => ProgramType::UInt8PointerPointer,
            Self::SignedPlainCharPointer => ProgramType::Int8PointerPointer,
        }
    }

    pub fn decayed_type_spelling(self) -> &'static str {
        match self {
            Self::Object(p) => p.slot_name(),
            Self::UnsignedPlainChar => "uint8**",
            Self::SignedPlainChar => "int8**",
            Self::UnsignedPlainCharPointer => "uint8***",
            Self::SignedPlainCharPointer => "int8***",
        }
    }
}

impl SliceElement {
    pub const fn of_thin_pointer_type(ty: ProgramType) -> Option<Self> {
        match ty {
            ProgramType::PointerTo(Pointee::Object(ScalarPointee::Number(n))) => {
                Some(Self::Number(n))
            }
            ProgramType::PointerTo(Pointee::Parameter(name)) => Some(Self::Parameter(name)),
            _ => None,
        }
    }

    pub fn slice_type_spelling(self) -> &'static str {
        match self {
            Self::Str => "Str",
            Self::Parameter(parameter) => {
                TypeParameterName::intern(&format!("Slice<{}>", parameter.name())).name()
            }
            Self::Number(n) => n.slice_name(),
        }
    }

    pub const fn thin_pointer_type(self) -> ProgramType {
        match self {
            Self::Number(n) => ProgramType::PointerTo(Pointee::Object(ScalarPointee::Number(n))),
            Self::Parameter(name) => ProgramType::PointerTo(Pointee::Parameter(name)),
            Self::Str => ProgramType::UInt8Pointer,
        }
    }
}

#[allow(non_upper_case_globals)]
impl ProgramType {
    pub const VoidPointer: Self = Self::PointerTo(Pointee::Object(ScalarPointee::Void));
    pub const VoidPointerPointer: Self = Self::PointerTo(Pointee::Slot(ScalarPointee::Void));

    /// A declaration can contain void *, but void is not addressable.
    pub const fn pointer_to(self) -> Option<Self> {
        Some(match self {
            Self::Number(n) => Self::PointerTo(Pointee::Object(ScalarPointee::Number(n))),
            Self::Parameter(name) => Self::PointerTo(Pointee::Parameter(name)),
            Self::PointerTo(Pointee::Object(object)) => Self::PointerTo(Pointee::Slot(object)),
            _ => return None,
        })
    }

    /// The access view excludes void and includes the pointer cells of a
    /// pointer array. Only `PointerTo` carries a declared thin target.
    pub const fn pointee_type(self) -> Option<Self> {
        match self {
            Self::VoidPointer => None,
            Self::PointerTo(target) => Some(target.program_type()),
            Self::Array(ArrayCell::Pointer(cell), _) => Some(cell.pointer_type()),
            _ => None,
        }
    }

    pub const fn array_elements(self) -> Option<(Self, u32)> {
        match self {
            Self::Array(cell, count) => Some((cell.program_type(), count)),
            _ => None,
        }
    }

    pub(crate) fn is_integer_up_to_64_bits(self) -> bool {
        MachineIntegerType::from_program_type(self).is_some_and(|ty| ty.bits() <= 64)
    }

    pub fn is_bool_or_numeric_up_to_64_bits(self) -> bool {
        matches!(self, Self::Bool | Self::Float32 | Self::Float64)
            || self.is_integer_up_to_64_bits()
    }

    pub(in crate::kernel) fn can_reuse_shared_value_as(self, target: Self) -> bool {
        self == target
            && (self.is_bool_or_numeric_up_to_64_bits() || matches!(self, Self::Parameter(_)))
    }

    pub fn is_bool_or_numeric(self) -> bool {
        matches!(self, Self::Bool | Self::Number(_))
    }

    pub fn is_pointer(self) -> bool {
        self.pointee_type().is_some()
            || matches!(
                self,
                Self::VoidPointer | Self::OpaquePointer | Self::FunctionPointer(_)
            )
    }

    pub fn is_object_pointer(self) -> bool {
        self.is_pointer() && !matches!(self, Self::FunctionPointer(_))
    }

    /// Whether a pointer of type `self` is a value of type `other`. `void *`
    /// converts to and from any object pointer type; so does Click's
    /// untyped [`Self::OpaquePointer`], which states no pointee type at all.
    pub fn pointer_types_compatible(self, other: Self) -> bool {
        let untyped = |ty| matches!(ty, Self::VoidPointer | Self::OpaquePointer);
        self == other
            || (self.is_object_pointer()
                && other.is_object_pointer()
                && (untyped(self) || untyped(other)))
    }

    /// Whether this is a wide pointer type, whose values carry an element
    /// count ([`ProgramType::SlicePointer`]).
    pub fn is_slice_pointer(self) -> bool {
        matches!(self, Self::SlicePointer(_))
    }

    /// `unsigned char *` or `signed char *` (plain `char *` is one of them).
    pub fn is_character_pointer(self) -> bool {
        matches!(self, Self::UInt8Pointer | Self::Int8Pointer)
    }

    /// Whether `self` and `other` are pointers to the two signednesses of
    /// one integer width, or the same pointer type: GCC and Clang convert
    /// between them with at most a `-Wpointer-sign` warning, and C11 6.5p7
    /// lets the signed or unsigned type corresponding to an object's type
    /// read it. A load through either reads the cell's bits in its own
    /// signedness ([`Self::read_cell`]).
    pub(crate) fn is_signedness_view_of(self, other: Self) -> bool {
        let width_class = |ty: ProgramType| match ty {
            Self::PointerTo(Pointee::Object(ScalarPointee::Number(NumericType::Integer(
                format,
            )))) if format.bits() <= 64 => Some(format.width()),
            _ => None,
        };
        self == other || width_class(self).is_some_and(|width| width_class(other) == Some(width))
    }

    pub fn array_element_type(self) -> Option<Self> {
        self.array_elements().map(|(element, _)| element)
    }

    pub const fn is_non_pointer_array(self) -> bool {
        matches!(self, Self::Array(ArrayCell::Number(_), _))
    }

    pub fn byte_width(self) -> u32 {
        match self {
            // The model assigns a word to an abstract field. The layout
            // expression sizeof(T) remains a separate value term.
            Self::Parameter(_) => ABSTRACT_VALUE_WIDTH,
            Self::Void => 0,
            Self::Bool => 1,
            Self::Number(n) => n.byte_width(),
            Self::PointerTo(_) | Self::OpaquePointer | Self::FunctionPointer(_) => {
                C_POINTER_BYTE_WIDTH
            }
            Self::SlicePointer(_) => WIDE_POINTER_BYTE_WIDTH,
            Self::Array(cell, count) => count.saturating_mul(cell.program_type().byte_width()),
        }
    }

    /// The Click spelling used by declarations. Keep trace spellings and
    /// this spelling separate. For example a declaration writes `double`
    /// while a proof trace calls the format `float64`.
    pub fn declaration_spelling(self) -> String {
        match self {
            Self::Bool => "Bool".into(),
            Self::Float32 => "float".into(),
            Self::Float64 => "double".into(),
            Self::PointerTo(target) => format!("{}*", target.program_type().declaration_spelling()),
            Self::FunctionPointer(signature) => signature.declaration_spelling(),
            Self::Array(ArrayCell::Number(n), _) => {
                format!("{}*", Self::Number(n).declaration_spelling())
            }
            Self::Array(ArrayCell::Pointer(element), length) => {
                format!("{}[{length}]", element.decayed_type_spelling())
            }
            _ => self.spelling().into(),
        }
    }

    pub(crate) fn spelling(self) -> &'static str {
        match self {
            Self::Parameter(name) => name.name(),
            Self::PointerTo(Pointee::Parameter(name)) => {
                TypeParameterName::intern(&format!("{}*", name.name())).name()
            }
            Self::PointerTo(Pointee::Object(p)) => p.pointer_name(),
            Self::PointerTo(Pointee::Slot(p)) => p.slot_name(),
            Self::Void => "void",
            Self::Bool => "bool",
            Self::OpaquePointer => "Pointer",
            Self::Number(n) => n.name(),
            Self::FunctionPointer(_) => "void (*)()",
            Self::Array(ArrayCell::Number(n), _) => n.pointer_name(),
            Self::Array(ArrayCell::Pointer(element), _) => element.decayed_type_spelling(),
            Self::SlicePointer(element) => element.slice_type_spelling(),
        }
    }
}

// Keep existing trace and layout spellings. Never print a process slot.
impl Debug for NumericType {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Integer(n) => Debug::fmt(n, f),
            Self::Float(n) => Debug::fmt(n, f),
        }
    }
}

impl Debug for SliceElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Number(n) => Debug::fmt(n, f),
            Self::Str => f.write_str("Str"),
            Self::Parameter(name) => f.debug_tuple("Parameter").field(name).finish(),
        }
    }
}

impl Debug for PointerArrayElement {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Object(ScalarPointee::Number(n)) => return Debug::fmt(n, f),
            Self::Object(ScalarPointee::Void) => "Void",
            Self::SignedPlainChar => "SignedPlainChar",
            Self::UnsignedPlainChar => "UnsignedPlainChar",
            Self::SignedPlainCharPointer => "SignedPlainCharPointer",
            Self::UnsignedPlainCharPointer => "UnsignedPlainCharPointer",
        })
    }
}

impl Debug for ProgramType {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Parameter(name) => f.debug_tuple("Parameter").field(&name).finish(),
            Self::Number(n) => Debug::fmt(&n, f),
            Self::Void => f.write_str("Void"),
            Self::Bool => f.write_str("Bool"),
            Self::OpaquePointer => f.write_str("Pointer"),
            Self::PointerTo(Pointee::Parameter(name)) => {
                f.debug_tuple("ParameterPointer").field(&name).finish()
            }
            Self::PointerTo(target) => write!(f, "{:?}Pointer", target.program_type()),
            Self::SlicePointer(element) => f.debug_tuple("SlicePointer").field(&element).finish(),
            Self::Array(ArrayCell::Number(n), len) => write!(f, "{n:?}Array({len})"),
            Self::Array(ArrayCell::Pointer(p), len) => {
                f.debug_tuple("PointerArray").field(&p).field(&len).finish()
            }
            Self::FunctionPointer(sig) => f.debug_tuple("FunctionPointer").field(&sig).finish(),
        }
    }
}
