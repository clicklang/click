# A local `%s` argument needs a matching C-string view

The caller establishes the local array's bytes, but the variadic interface asks for a view through `stdio::string_arg`. This call cannot supply that iterated view from its current facts.

```c filename=integer_stated_cstr_unbounded.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int copy_name(char *buf, int n)
{
	char tmp[3];
	tmp[0] = 'a';
	tmp[1] = 'b';
	tmp[2] = '\0';
	return snprintf(buf, 8, "%s", tmp);
}
```

```click
import click::c::stdio;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "integer_stated_cstr_unbounded.c";

int32 copy_name(char buf[], int32 n) {
    requires n == 2;
    owns buf[0..8];
    ensures result == n;
} by {
    step();
    step();
    step();
    step();
    have forall (k: uint64) { 0u64 <= k and k < 2u64 implies tmp[k] != 0u8 } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(tmp[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and k < n as uint64 implies tmp[k] != 0u8 } by {
        intro() {
            intro() {
                have k < 2u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 2u64 implies tmp[k] != 0u8 }, k);
                close();
            }
        }
    }
    have forall (k: uint64) { 0u64 <= k and k < n as uint64 + 1u64 implies defined(tmp[k]) } by {
        intro() {
            intro() {
                have k < 3u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(tmp[k]) }, k);
                close();
            }
        }
    }
    have copy_name.string_literal(0)[0] == 37 by { close(); }
    have copy_name.string_literal(0)[1] == 115 by { close(); }
    have stdio::buffer_fields(copy_name.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(copy_name.string_literal(0), 1u64, 1, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(n as uint64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil) by { close(); }
    have stdio::buffer_fields(copy_name.string_literal(0), 0u64, 2, List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List<VarArg>::Nil), List<uint64>::Cons(n as uint64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil) by { close(); }
    have stdio::output_size(List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil)) == n as uint64 by { close(); }
    have stdio::string_arg(List<VarArg>::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List<VarArg>::Nil), 0) == tmp as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(n as uint64, List<uint64>::Nil), 0) == n as uint64 by { close(); }
    step(snprintf, { n: 2u64, count: 1, lengths: List<uint64>::Cons(n as uint64, List<uint64>::Nil), fields: List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), n as uint64), List<PrintField>::Nil) });
}
```

```expect
fail: assembling `views cstr_at
```
