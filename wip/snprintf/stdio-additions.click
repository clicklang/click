// Buffer formatting. Keep string addresses in the plan and read their
// bytes only in the postcondition, where the memory state is explicit.
spec enum PrintField {
    Invalid,
    Byte(uint8),
    Number(VarArg, uint64, uint64),
    String(uint8*, uint64),
}

function string_arg(args: List<VarArg>, i: int32) -> uint8* decreases args {
    match args {
        List::Nil => 0,
        List::Cons(arg, rest) => match arg {
            VarArg::CharPtr(p) => if i == 0 { p } else { stdio::string_arg(rest, i - 1) },
            VarArg::Int(_) => stdio::string_arg(rest, i),
            VarArg::UInt(_) => stdio::string_arg(rest, i),
            VarArg::Long(_) => stdio::string_arg(rest, i),
            VarArg::ULong(_) => stdio::string_arg(rest, i),
        },
    }
}

function string_size(lengths: List<uint64>, i: int32) -> uint64 decreases i {
    match lengths {
        List::Nil => 0u64,
        List::Cons(n, rest) => if i > 0 { stdio::string_size(rest, i - 1) } else { n },
    }
}

function invalid_format() -> List<PrintField> {
    List::Cons(PrintField::Invalid, List<PrintField>::Nil)
}

function conversion(c: uint8, arg: VarArg, width: uint64, zero: uint64) -> PrintField {
    match arg {
        VarArg::Int(v) =>
            if c == 99u8 and width == 0u64 and zero == 0u64 {
                PrintField::Byte(v as uint8)
            } else {
                if c == 100u8 or c == 105u8 { PrintField::Number(arg, width, zero) }
                else { PrintField::Invalid }
            },
        VarArg::UInt(_) => if c == 117u8 { PrintField::Number(arg, width, zero) } else { PrintField::Invalid },
        VarArg::Long(_) => PrintField::Invalid,
        VarArg::ULong(_) => PrintField::Invalid,
        VarArg::CharPtr(_) => PrintField::Invalid,
    }
}

function buffer_fields(s: uint8[], k: uint64, remaining: int32, args: List<VarArg>,
        lengths: List<uint64>, count: int32, directive: Bool, width: uint64, zero: uint64)
    -> List<PrintField> decreases remaining
{
    if remaining <= 0 {
        if directive or count != 0 { stdio::invalid_format() } else {
            match args {
                List::Nil => match lengths {
                    List::Nil => List<PrintField>::Nil,
                    List::Cons(_, unused) => stdio::invalid_format(),
                },
                List::Cons(_, unused) => stdio::invalid_format(),
            }
        }
    } else {
        if not directive {
            if s[k] == 37u8 {
                stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true, 0u64, 0u64)
            } else {
                List::Cons(PrintField::Byte(s[k]),
                    stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
            }
        } else {
            if s[k] >= 48u8 and s[k] <= 57u8 {
                if width > 4096u64 { stdio::invalid_format() } else {
                    stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true,
                        width * 10u64 + (s[k] - 48u8) as uint64,
                        if width == 0u64 and s[k] == 48u8 { 1u64 } else { zero })
                }
            } else {
                if width > 4096u64 { stdio::invalid_format() } else {
                    if s[k] == 37u8 and width == 0u64 and zero == 0u64 {
                        List::Cons(PrintField::Byte(37u8),
                            stdio::buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
                    } else {
                        match args {
                            List::Nil => stdio::invalid_format(),
                            List::Cons(arg, rest) =>
                                if s[k] == 115u8 and width == 0u64 and zero == 0u64 and count > 0 {
                                    match lengths {
                                        List::Nil => stdio::invalid_format(),
                                        List::Cons(n, tail) => List::Cons(
                                            match arg {
                                                VarArg::CharPtr(p) => if n <= 2147483647u64 { PrintField::String(p, n) } else { PrintField::Invalid },
                                                VarArg::Int(_) => PrintField::Invalid,
                                                VarArg::UInt(_) => PrintField::Invalid,
                                                VarArg::Long(_) => PrintField::Invalid,
                                                VarArg::ULong(_) => PrintField::Invalid,
                                            },
                                            stdio::buffer_fields(s, k + 1u64, remaining - 1, rest, tail, count - 1, false, 0u64, 0u64)),
                                    }
                                } else {
                                    List::Cons(stdio::conversion(s[k], arg, width, zero),
                                        stdio::buffer_fields(s, k + 1u64, remaining - 1, rest, lengths, count, false, 0u64, 0u64))
                                },
                        }
                    }
                }
            }
        }
    }
}

function print_length(f: PrintField) -> uint64 {
    match f {
        PrintField::Invalid => 2147483648u64,
        PrintField::Byte(_) => 1u64,
        PrintField::Number(arg, width, _) => stdio::argument_length(arg, width) as uint64,
        PrintField::String(_, n) => n,
    }
}

function output_size(fields: List<PrintField>) -> uint64 decreases fields {
    match fields {
        List::Nil => 0u64,
        List::Cons(f, rest) => stdio::print_length(f) + stdio::output_size(rest),
    }
}

// A byte is either rendered from a value, or copied from a borrowed
// string. A pure function of a pointer must not fetch its contents.
spec enum PrintByte {
    Rendered(uint8),
    Copy(uint8*, uint64),
}

function output_byte(fields: List<PrintField>, k: uint64) -> PrintByte decreases fields {
    match fields {
        List::Nil => PrintByte::Rendered(0u8),
        List::Cons(f, rest) =>
            if k < stdio::print_length(f) {
                match f {
                    PrintField::Invalid => PrintByte::Rendered(0u8),
                    PrintField::Byte(b) => PrintByte::Rendered(b),
                    PrintField::String(p, _) => PrintByte::Copy(p, k),
                    PrintField::Number(arg, width, zero) => PrintByte::Rendered(
                        stdio::field_char(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width, zero, k)),
                }
            } else {
                stdio::output_byte(rest, k - stdio::print_length(f))
            },
    }
}
