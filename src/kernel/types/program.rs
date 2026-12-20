//! Compositional program types. Numeric leaves retain the target machine
//! type. A declarator stores one canonical edge to its child, including
//! arrays and unsized Rust slice targets.
use super::{CallbackSignature, MachineIntegerType, TypeParameterName};
use std::fmt::{self, Debug, Formatter};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ProgramType {
    Parameter(TypeParameterName),
    Void,
    Bool,
    Number(NumericType),
    /// A declared tag, including incomplete and recursive records.
    Struct(crate::NominalId),
    Union(crate::NominalId),
    /// A child type is canonical, so a pointer or array occupies one
    /// fixed-size node regardless of the depth of the declarator.
    Pointer(crate::TypeId<Self>),
    Array(crate::TypeId<Self>, u32),
    /// The target of Click's untyped `Pointer`. Unlike C `void`, this
    /// never confers C conversion rules or a byte view.
    Opaque,
    /// A function designator. Only its address is a first-class value.
    Function(CallbackSignature),
    /// Unsized pointees. A pointer to either carries an element count.
    /// Keeping `str` distinct from `[u8]` preserves the UTF-8 invariant.
    Slice(crate::TypeId<Self>),
    Str,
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

// Numeric names remain constant patterns for the corresponding machine type.
macro_rules! numeric_names {
    ($($n:ident => $kind:ident($ty:ident), $text:literal;)+) => {
        #[allow(non_upper_case_globals)]
        impl NumericType {
            $(pub const $n: Self = Self::$kind($ty::$n);)+
            pub const fn name(self) -> &'static str {
                match self { $(Self::$n => $text,)+ }
            }
        }
        #[allow(non_upper_case_globals)]
        impl ProgramType {
            $(pub const $n: Self = Self::Number(NumericType::$n);)+
        }
    };
}

numeric_names! {
    Int8 => Integer(MachineIntegerType), "int8";
    Int16 => Integer(MachineIntegerType), "int16";
    Int32 => Integer(MachineIntegerType), "int32";
    UInt8 => Integer(MachineIntegerType), "uint8";
    UInt16 => Integer(MachineIntegerType), "uint16";
    UInt32 => Integer(MachineIntegerType), "uint32";
    Int64 => Integer(MachineIntegerType), "int64";
    UInt64 => Integer(MachineIntegerType), "uint64";
    Int128 => Integer(MachineIntegerType), "int128";
    UInt128 => Integer(MachineIntegerType), "uint128";
    Float32 => Float(KernelFloatType), "float32";
    Float64 => Float(KernelFloatType), "float64";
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

impl ProgramType {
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

    pub fn is_numeric_scalar(self) -> bool {
        matches!(self, Self::Number(_))
    }

    /// Whether a pointer of type `self` is a value of type `other`. `void *`
    /// converts to and from any object pointer type; so does Click's
    /// untyped `Pointer(Opaque)`, which states no pointee type at all.
    pub fn pointer_types_compatible(self, other: Self) -> bool {
        let untyped = |ty| {
            matches!(
                ty,
                Self::Pointer(interned!(Self::Void)) | Self::Pointer(interned!(Self::Opaque))
            )
        };
        self == other
            || (self.is_object_pointer()
                && other.is_object_pointer()
                && (untyped(self) || untyped(other)))
    }

    /// `unsigned char *` or `signed char *` (plain `char *` is one of them).
    pub fn is_character_pointer(self) -> bool {
        matches!(
            self,
            Self::Pointer(interned!(Self::UInt8)) | Self::Pointer(interned!(Self::Int8))
        )
    }

    /// Whether `self` and `other` are pointers to the two signednesses of
    /// one integer width, or the same pointer type: GCC and Clang convert
    /// between them with at most a `-Wpointer-sign` warning, and C11 6.5p7
    /// lets the signed or unsigned type corresponding to an object's type
    /// read it. A load through either reads the cell's bits in its own
    /// signedness ([`Self::read_cell`]).
    pub(crate) fn is_signedness_view_of(self, other: Self) -> bool {
        let width_class = |ty: Self| {
            let format = MachineIntegerType::from_program_type(ty.pointee()?)?;
            // The C input profile permits integer pointer views through
            // 64 bits. 128-bit cells are kernel-only here.
            match format {
                MachineIntegerType::Int128 | MachineIntegerType::UInt128 => None,
                value => Some(value.width()),
            }
        };
        self == other || width_class(self).is_some_and(|width| width_class(other) == Some(width))
    }

    pub fn declaration_spelling(self) -> String {
        match self {
            Self::Bool => "Bool".into(),
            Self::Float32 => "float".into(),
            Self::Float64 => "double".into(),
            Self::Pointer(interned!(Self::Function(signature))) => signature.declaration_spelling(),
            _ => crate::kernel::program_type_spelling(self).into(),
        }
    }
}

impl Debug for NumericType {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Integer(n) => Debug::fmt(n, f),
            Self::Float(n) => Debug::fmt(n, f),
        }
    }
}
