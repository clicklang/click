//! Integer formats. Spelling, signedness and bit width are properties of
//! the same one-byte type used for binders, constants and producers.
//! A carrier, ABI layout or load decoder can have a different width.
use num_bigint::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum MachineIntegerWidth {
    Bits8,
    Bits16,
    Bits32,
    Bits64,
    Bits128,
}

impl MachineIntegerWidth {
    pub const fn bits(self) -> u32 {
        match self {
            Self::Bits8 => 8,
            Self::Bits16 => 16,
            Self::Bits32 => 32,
            Self::Bits64 => 64,
            Self::Bits128 => 128,
        }
    }
}

// Both directions are exhaustive. Keep the historical type order.
macro_rules! integer_formats {
    ($($variant:ident => ($width:ident, $signed:literal, $name:literal)),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
        pub enum MachineIntegerType {
            $($variant,)+
        }

        impl MachineIntegerType {
            pub const fn new(width: MachineIntegerWidth, signed: bool) -> Self {
                match (width, signed) {
                    $((MachineIntegerWidth::$width, $signed) => Self::$variant,)+
                }
            }

            pub const fn width(self) -> MachineIntegerWidth {
                match self {
                    $(Self::$variant => MachineIntegerWidth::$width,)+
                }
            }

            pub const fn is_signed(self) -> bool {
                match self {
                    $(Self::$variant => $signed,)+
                }
            }

            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)+
                }
            }

        }
    }
}

integer_formats! {
    Int8 => (Bits8, true, "int8"),
    Int16 => (Bits16, true, "int16"),
    Int32 => (Bits32, true, "int32"),
    UInt8 => (Bits8, false, "uint8"),
    UInt16 => (Bits16, false, "uint16"),
    UInt32 => (Bits32, false, "uint32"),
    Int64 => (Bits64, true, "int64"),
    UInt64 => (Bits64, false, "uint64"),
    Int128 => (Bits128, true, "int128"),
    UInt128 => (Bits128, false, "uint128"),
}

impl MachineIntegerType {
    pub const fn bits(self) -> u32 {
        self.width().bits()
    }

    pub const fn byte_width(self) -> u32 {
        self.bits() / 8
    }

    /// Narrow integers occupy a 32-bit carrier.
    pub(crate) const fn carrier_bytes(self) -> u32 {
        if self.bits() < 32 {
            4
        } else {
            self.byte_width()
        }
    }

    /// Erased roots of a width are keyed at its signed format.
    pub(crate) const fn signed_of_width(self) -> Self {
        Self::new(self.width(), true)
    }

    /// Whether every source value is representable with its numeric meaning.
    pub const fn contains(self, source: Self) -> bool {
        match (self.is_signed(), source.is_signed()) {
            (true, false) => self.bits() > source.bits(),
            (false, true) => false,
            _ => self.bits() >= source.bits(),
        }
    }

    pub const fn mask(self) -> u128 {
        if self.bits() == 128 {
            u128::MAX
        } else {
            (1u128 << self.bits()) - 1
        }
    }

    /// Inclusive exact numeric bounds. The largest allocation is 128 bits.
    pub fn bounds(self) -> (BigInt, BigInt) {
        crate::instrumentation::record_deterministic_work(self.bits() as usize * 2);
        if self.is_signed() {
            let upper = (self.mask() >> 1) as i128;
            (BigInt::from(-upper - 1), BigInt::from(upper))
        } else {
            (BigInt::from(0), BigInt::from(self.mask()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelType, Sort};

    #[test]
    fn all_formats_are_their_own_program_and_binder_identity() {
        assert_eq!(size_of::<MachineIntegerType>(), 1);
        for format in crate::kernel::machine_integer::FORMATS {
            assert_eq!(
                MachineIntegerType::new(format.width(), format.is_signed()),
                format
            );
            assert_eq!(format.signed_of_width().bits(), format.bits());
            let ty = format.program_type();
            assert_eq!(MachineIntegerType::from_program_type(ty), Some(format));
            let domain = Sort::for_program_value(ty).unwrap();
            assert_eq!(domain, Sort::ProgramInteger(format));
            assert_eq!(
                domain.value_type(),
                Some(KernelType::machine_integer(format))
            );
        }
    }
}
