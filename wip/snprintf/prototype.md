```c filename=out.c
int show(char *buf, unsigned long size, const char *fmt, ...);
int run(char *buf) { char tmp[1]; tmp[0] = 0; return show(buf, 3, "%s", tmp); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";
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
            VarArg::CharPtr(p) => if i == 0 { p } else { string_arg(rest, i - 1) },
            VarArg::Int(_) => string_arg(rest, i),
            VarArg::UInt(_) => string_arg(rest, i),
            VarArg::Long(_) => string_arg(rest, i),
            VarArg::ULong(_) => string_arg(rest, i),
        },
    }
}

function string_size(lengths: List<uint64>, i: int32) -> uint64 decreases i {
    match lengths {
        List::Nil => 0u64,
        List::Cons(n, rest) => if i > 0 { string_size(rest, i - 1) } else { n },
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
        if directive or count != 0 { invalid_format() } else {
            match args {
                List::Nil => match lengths {
                    List::Nil => List<PrintField>::Nil,
                    List::Cons(_, unused) => invalid_format(),
                },
                List::Cons(_, unused) => invalid_format(),
            }
        }
    } else {
        if not directive {
            if s[k] == 37u8 {
                buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true, 0u64, 0u64)
            } else {
                List::Cons(PrintField::Byte(s[k]),
                    buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
            }
        } else {
            if s[k] >= 48u8 and s[k] <= 57u8 {
                if width > 4096u64 { invalid_format() } else {
                    buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, true,
                        width * 10u64 + (s[k] - 48u8) as uint64,
                        if width == 0u64 and s[k] == 48u8 { 1u64 } else { zero })
                }
            } else {
                if width > 4096u64 { invalid_format() } else {
                    if s[k] == 37u8 and width == 0u64 and zero == 0u64 {
                        List::Cons(PrintField::Byte(37u8),
                            buffer_fields(s, k + 1u64, remaining - 1, args, lengths, count, false, 0u64, 0u64))
                    } else {
                        match args {
                            List::Nil => invalid_format(),
                            List::Cons(arg, rest) =>
                                if s[k] == 115u8 and width == 0u64 and zero == 0u64 and count > 0 {
                                    match lengths {
                                        List::Nil => invalid_format(),
                                        List::Cons(n, tail) => List::Cons(
                                            match arg {
                                                VarArg::CharPtr(p) => if n <= 2147483647u64 { PrintField::String(p, n) } else { PrintField::Invalid },
                                                VarArg::Int(_) => PrintField::Invalid,
                                                VarArg::UInt(_) => PrintField::Invalid,
                                                VarArg::Long(_) => PrintField::Invalid,
                                                VarArg::ULong(_) => PrintField::Invalid,
                                            },
                                            buffer_fields(s, k + 1u64, remaining - 1, rest, tail, count - 1, false, 0u64, 0u64)),
                                    }
                                } else {
                                    List::Cons(conversion(s[k], arg, width, zero),
                                        buffer_fields(s, k + 1u64, remaining - 1, rest, lengths, count, false, 0u64, 0u64))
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
        List::Cons(f, rest) => print_length(f) + output_size(rest),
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
            if k < print_length(f) {
                match f {
                    PrintField::Invalid => PrintByte::Rendered(0u8),
                    PrintField::Byte(b) => PrintByte::Rendered(b),
                    PrintField::String(p, _) => PrintByte::Copy(p, k),
                    PrintField::Number(arg, width, zero) => PrintByte::Rendered(
                        stdio::field_char(stdio::argument_negative(arg), stdio::argument_magnitude(arg), width, zero, k)),
                }
            } else {
                output_byte(rest, k - print_length(f))
            },
    }
}
// C11 7.21.6.5. The field list describes the complete, unclipped
// output. Invalid formats contribute an out-of-range field. At most
// INT_MAX fields of length at most INT_MAX + 1 fit in a uint64 sum.
extern int32 show(uint8 buffer[], uint64 size, const uint8 *format, ...args) {
    let n: uint64;
    let count: int32;
    let lengths: List<uint64>;
    let fields: List<PrintField>;
    views click::c::string::cstr_at(format, n);
    requires n <= 2147483647u64;
    requires size <= 2147483647u64;
    requires 0 <= count;
    requires fields == buffer_fields(format, 0u64, n as int32, args, lengths, count, false, 0u64, 0u64);
    requires output_size(fields) <= 2147483647u64;
    forall (i: int32) where 0 <= i and i < count {
        views click::c::string::cstr_at(string_arg(args, i), string_size(lengths, i));
    }
    owns uninitialized(buffer[0..size]);
    ensures result == output_size(fields) as int32;
    ensures 0 <= result;
    ensures forall (k: uint64) { k < output_size(fields) and k + 1u64 < size implies defined(buffer[k]) };
    ensures forall (k: uint64) { k < output_size(fields) and k + 1u64 < size implies buffer[k] == match output_byte(fields, k) {
        PrintByte::Rendered(b) => b,
        PrintByte::Copy(p, j) => p[j],
    } };
    ensures result as uint64 < size implies buffer[result as uint64] == 0u8;
    ensures result as uint64 < size implies defined(buffer[result as uint64]);
    ensures size != 0u64 and result as uint64 >= size implies buffer[size - 1u64] == 0u8;
    ensures size != 0u64 and result as uint64 >= size implies defined(buffer[size - 1u64]);
    ensures forall (k: uint64) { result as uint64 < k and k < size implies buffer[k] == old(buffer[k]) };
}
int run(char buf[]) {
    owns buf[0..3];
    ensures result == 0;
} by {
    step(); step();
    have run.string_literal(0)[0] == 37 by { close(); }
    have run.string_literal(0)[1] == 115 by { close(); }
    have buffer_fields(run.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have buffer_fields(run.string_literal(0), 1u64, 1, List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List::Cons(PrintField::String(tmp as (const uint8 *), 0u64), List::Nil) by { close(); }
    have buffer_fields(run.string_literal(0), 0u64, 2, List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List::Cons(PrintField::String(tmp as (const uint8 *), 0u64), List::Nil) by { close(); }
    have output_size(buffer_fields(run.string_literal(0), 0u64, 2, List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64)) == 0u64 by { close(); }
    have output_size(buffer_fields(run.string_literal(0), 0u64, 2, List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64)) <= 2147483647u64 by { close(); }
    have string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0) == tmp as (const uint8 *) by { close(); }
    have string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) == 0u64 by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) implies string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0)[k] != 0u8 } by {
        intro() { intro() { have false by { deduce(k < string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0), string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) == 0u64); } close(); } }
    }
    have string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0)[string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0)] == 0u8 by { close(); }
    have defined(string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0)[0u64]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 1u64 implies defined(string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0)[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) + 1u64) implies defined(string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0)[k]) } by {
        intro() { intro() { have k < 1u64 by { close(); } instantiate(forall (k: uint64) { 0u64 <= k and k < 1u64 implies defined(string_arg(List::Cons(VarArg::CharPtr(tmp as (const uint8 *)), List::Nil), 0)[k]) }, k); close(); } }
    }
    step(show, { fields: List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), 0u64), List<PrintField>::Nil), n: 2u64, count: 1, lengths: List<uint64>::Cons(0u64, List<uint64>::Nil) });
}
```
