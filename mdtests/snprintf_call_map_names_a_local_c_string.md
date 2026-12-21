# An `snprintf` call map names a local C string

The local array is initialized at the call, and the call map supplies its length and field plan.

```c filename=out.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);
int run(char *buf) { char tmp[1]; tmp[0] = 0; return snprintf(buf, 3, "%s", tmp); }
```
```click
import click::c::stdio;
import click::c::string;
verifying "out.c";
int run(char buf[]) {
    owns buf[0..3];
    ensures result == 0;
} by {
    step(); step();
    have run.string_literal(0)[0] == 37 by { close(); }
    have run.string_literal(0)[1] == 115 by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 2u64, 0, List<VarArg>::Nil, List<uint64>::Nil, 0, false, 0u64, 0u64) == List<PrintField>::Nil by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 1u64, 1, List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, true, 0u64, 0u64) == List::Cons(PrintField::String(tmp as (const uint8 *), 0u64), List::Nil) by { close(); }
    have stdio::buffer_fields(run.string_literal(0), 0u64, 2, List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64) == List::Cons(PrintField::String(tmp as (const uint8 *), 0u64), List::Nil) by { close(); }
    have stdio::output_size(stdio::buffer_fields(run.string_literal(0), 0u64, 2, List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64)) == 0u64 by { close(); }
    have stdio::output_size(stdio::buffer_fields(run.string_literal(0), 0u64, 2, List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), List<uint64>::Cons(0u64, List<uint64>::Nil), 1, false, 0u64, 0u64)) <= 2147483647u64 by { close(); }
    have stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0) == tmp as (const uint8 *) by { close(); }
    have stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) == 0u64 by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) implies stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[k] != 0u8 } by {
        intro() { intro() { have false by { deduce(k < stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0), stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) == 0u64); } close(); } }
    }
    have stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0)] == 0u8 by {
        rewrite(stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0), 0u64);
        rewrite(stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0), tmp as (const uint8 *));
        close();
    }
    have defined(stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[0u64]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 1u64 implies defined(stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and to_integer(k) < to_integer(stdio::string_size(List<uint64>::Cons(0u64, List<uint64>::Nil), 0) + 1u64) implies defined(stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[k]) } by {
        intro() { intro() { have k < 1u64 by { close(); } instantiate(forall (k: uint64) { 0u64 <= k and k < 1u64 implies defined(stdio::string_arg(List::Cons(VarArg::Arg(CArgType::CharPtr, pack(tmp as (const uint8 *))), List::Nil), 0)[k]) }, k); close(); } }
    }
    step(snprintf, { fields: List<PrintField>::Cons(PrintField::String(tmp as (const uint8 *), 0u64), List<PrintField>::Nil), n: 2u64, count: 1, lengths: List<uint64>::Cons(0u64, List<uint64>::Nil) });
}
```

```expect
pass
```
