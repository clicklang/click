# A buffer directive can read only its remaining bytes

The last two bytes of `%llu` form a complete `lu` directive after a
width. Shortening the visible prefix to only `l` or `ll` must produce
an invalid field, even though the backing literal still contains `u`.

```c filename=modifiers.c
const char *fmt(void) { return "%llu"; }
```

```click
import click::c::stdio;
import click::c::stdarg;
verifying "modifiers.c";

const char* fmt() {
    ensures result == fmt.string_literal(0);
    ensures stdio::buffer_fields(fmt.string_literal(0), 2u64, 2,
        List::Cons(VarArg::Arg(CArgType::ULong, pack(17u64)), List<VarArg>::Nil),
        List<uint64>::Nil, 0, true, 5u64, 1u64) ==
        List::Cons(PrintField::Number(VarArg::Arg(CArgType::ULong, pack(17u64)), 5u64, 1u64),
            List<PrintField>::Nil);
    ensures stdio::buffer_fields(fmt.string_literal(0), 2u64, 1,
        List::Cons(VarArg::Arg(CArgType::ULong, pack(17u64)), List<VarArg>::Nil),
        List<uint64>::Nil, 0, true, 5u64, 1u64) == stdio::invalid_format();
    ensures stdio::buffer_fields(fmt.string_literal(0), 1u64, 2,
        List::Cons(VarArg::Arg(CArgType::ULongLong, pack(17u64)), List<VarArg>::Nil),
        List<uint64>::Nil, 0, true, 0u64, 0u64) == stdio::invalid_format();
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
