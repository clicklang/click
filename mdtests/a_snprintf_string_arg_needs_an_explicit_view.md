# An iterated `%s` view needs an explicit view

The call states the direct equality between `s` and the literal, but the variadic interface views the pointer through `string_arg`. Without a held `cstr_at(s, 2u64)` view, the call cannot establish that iterated view from the equality alone.

```c filename=chained_literal_view.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int chained(char *buf, const char *s, const char *t)
{
	return snprintf(buf, 8, "%s", s);
}
```

```click
import click::c::stdio;
verifying "chained_literal_view.c";

int32 chained(char buf[], const char *s, const char *t) {
    requires s == t and t == chained.string_literal(0);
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
fail: assembling `views cstr_at
```
