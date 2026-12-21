# A pointer stated equal to two literals views neither

The call needs a C-string view for `s`, but its contract states that `s` equals two distinct literals. Neither literal supplies an unambiguous view to the iterated `%s` requirement.

```c filename=two_literal_views.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int show(char *buf, const char *s)
{
	const char *k = "k";
	const char *m = "M";
	return snprintf(buf, 8, "%s", s);
}
```

```click
import click::c::stdio;
verifying "two_literal_views.c";

int32 show(char buf[], const char *s) {
    requires s == show.string_literal(0) and s == show.string_literal(1);
    owns buf[0..8];
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    have show.string_literal(2)[0] == 37 by { close(); }
    have show.string_literal(2)[1] == 115 by { close(); }
    have stdio::buffer_fields(show.string_literal(2), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(show.string_literal(2), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(1u64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 1u64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(show.string_literal(2), 0u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(1u64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 1u64), List<PrintField>::Nil) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 1u64), List<PrintField>::Nil)) == 1u64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List<VarArg>::Nil), 0) == s as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(1u64, List<uint64>::Nil), 0) == 1u64 by { close(); }
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(1u64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(s as (const uint8 *), 1u64), List<PrintField>::Nil) });
}
```

```expect
fail: cannot supply `views cstr_at
```
