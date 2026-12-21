# A formatted length with empty pieces round-trips

`snprintf`'s field plan states its result as the sum of its pieces' lengths
converted to `int32`. The three `%s` pieces here are empty strings, so the
output size equals `decimal_length(value)`. The call's result fact raises and
lowers to the same term
([raise-lower principle](../docs/internals/raise-lower-principle.md)).

```c filename=empty_pieces.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int empty_pieces(char *buf, int len, unsigned int value)
{
	return snprintf(buf, len, "%u%s%s%s", value, "", "", "");
}
```

```click
import click::c::string;
import click::c::stdio;
import click::c::stdarg;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "empty_pieces.c";

int32 empty_pieces(char buf[], int32 len, uint32 value) {
    requires 1 <= len;
    requires to_integer(stdio::decimal_length(value as uint64)) <= 2147483647;
    views string::cstr_at(empty_pieces.string_literal(1) as (const uint8 *), 0u64);
    views string::cstr_at(empty_pieces.string_literal(2) as (const uint8 *), 0u64);
    views string::cstr_at(empty_pieces.string_literal(3) as (const uint8 *), 0u64);
    owns buf[0..len as uint64];
    ensures result == stdio::decimal_length(value as uint64) as int32;
} by {
    have 0 <= len and len <= 2147483647 by close();
    have to_integer(len as uint64) == to_integer(len) by { deduce(0 <= to_integer(len), to_integer(len) <= 2147483647); }
    have len as uint64 != 0u64;
    have empty_pieces.string_literal(0)[0] == 37 by { close(); }
    have empty_pieces.string_literal(0)[1] == 117 by { close(); }
    have empty_pieces.string_literal(0)[2] == 37 by { close(); }
    have empty_pieces.string_literal(0)[3] == 115 by { close(); }
    have empty_pieces.string_literal(0)[4] == 37 by { close(); }
    have empty_pieces.string_literal(0)[5] == 115 by { close(); }
    have empty_pieces.string_literal(0)[6] == 37 by { close(); }
    have empty_pieces.string_literal(0)[7] == 115 by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 8u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 7u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 6u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 5u64, 3, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)), 2, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil)) by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 4u64, 4, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil)), 2, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil)) by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 3u64, 5, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil))), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 3, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil))) by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 2u64, 6, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil))), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 3, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil))) by { close(); }
    have stdarg::payload_matches(VarArg::Arg(CArgType::UInt, pack(value))) by close();
    have stdio::format_accepts(empty_pieces.string_literal(0), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Nil), FormatState::Directive(0u64, 0u64, 0u64)) by {
        reveal(stdio::format_accepts(empty_pieces.string_literal(0), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Nil), FormatState::Directive(0u64, 0u64, 0u64)));
        close();
    }
    have stdio::conversion(empty_pieces.string_literal(0), 1u64, 0u64, VarArg::Arg(CArgType::UInt, pack(value)), 0u64, 0u64)
        == PrintField::Unsigned(value, 0u64, 0u64) by {
        reveal(stdio::conversion(empty_pieces.string_literal(0), 1u64, 0u64, VarArg::Arg(CArgType::UInt, pack(value)), 0u64, 0u64));
        close();
    }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 1u64, 7, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)))), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 3, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(value, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil)))) by { close(); }
    have stdio::buffer_fields(empty_pieces.string_literal(0), 0u64, 8, List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)))), List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 3, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::Unsigned(value, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil)))) by { close(); }
    have stdio::print_length(PrintField::Unsigned(value, 0u64, 0u64)) == stdio::decimal_length(value as uint64) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::Unsigned(value, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil))))) == stdio::decimal_length(value as uint64) by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)))), 0) == empty_pieces.string_literal(1) as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 0) == 0u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)))), 1) == empty_pieces.string_literal(2) as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 1) == 0u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(1) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(2) as (const uint8 *))), List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(empty_pieces.string_literal(3) as (const uint8 *))), List<VarArg>::Nil)))), 2) == empty_pieces.string_literal(3) as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), 2) == 0u64 by { close(); }
    step(snprintf, { count: 3, lengths: List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Cons(0u64, List<uint64>::Nil))), fields: List<PrintField>::Cons(PrintField::Unsigned(value, 0u64, 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(1) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(2) as (const uint8 *), 0u64), List<PrintField>::Cons(PrintField::String(empty_pieces.string_literal(3) as (const uint8 *), 0u64), List<PrintField>::Nil)))) });
}
```

```expect
pass
```
