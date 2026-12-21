# A stated pointer equality and view reach a string literal

The caller states that `s` names the format literal and lends its C-string view. The view is logically implied by that equality; spelling it lets the variadic interface match the `%s` pointer returned by `string_arg`. Both functions keep their original C calls and result claim.

```c filename=stated_literal_views.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int direct(char *buf, const char *s)
{
	return snprintf(buf, 8, "%s", s);
}

int chained(char *buf, const char *s, const char *t)
{
	return snprintf(buf, 8, "%s", s);
}
```

```click
import click::c::stdio;
import click::c::string;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "stated_literal_views.c";

int32 direct(char buf[], const char *s) {
    requires s == direct.string_literal(0);
    views string::cstr_at(s, 2u64);
    owns buf[0..8];
    ensures result == 2;
} by {
    have direct.string_literal(0)[0] == 37 by { close(); }
    have direct.string_literal(0)[1] == 115 by { close(); }
    have stdio::buffer_fields(direct.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(direct.string_literal(0), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(2u64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(direct.string_literal(0), 0u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(2u64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil)) == 2u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), 0) == s as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0) == 2u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), 0) == direct.string_literal(0) as (const uint8 *) by { close(); }
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(2u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil) });
}

int32 chained(char buf[], const char *s, const char *t) {
    requires s == t and t == chained.string_literal(0);
    views string::cstr_at(s, 2u64);
    owns buf[0..8];
    ensures result == 2;
} by {
    have s == chained.string_literal(0) by { close(); }
    have chained.string_literal(0)[0] == 37 by { close(); }
    have chained.string_literal(0)[1] == 115 by { close(); }
    have stdio::buffer_fields(chained.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(chained.string_literal(0), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(2u64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(chained.string_literal(0), 0u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(2u64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil)) == 2u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), 0) == s as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(2u64, List<uint64>::Nil), 0) == 2u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), 0) == chained.string_literal(0) as (const uint8 *) by { close(); }
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(2u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 2u64), List<PrintField>::Nil) });
}
```

```expect
pass
```
