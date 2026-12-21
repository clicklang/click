# Generic matching sees the logical payload of a C argument

The first parameter tells the callee which C type to fetch. The
precondition checks the exact rank. After that selection, a generic
helper can recover either signed rank at the fallback's logical type
`int64`. The unsigned argument has the same width and selects the fallback.

```c filename=pick.c
long pick(int code, long fallback, ...);
long from_long(long x) { return pick(0, 99L, x); }
long from_long_long(long long x) { return pick(1, 99L, x); }
long from_unsigned(unsigned long long x) { return pick(2, 99L, x); }
```

```click
import click::c::stdarg;
verifying "pick.c";

function argument_code(args: List<VarArg>) -> int32 {
    match args {
        List::Nil => -1,
        List::Cons(arg, _) => match arg {
            VarArg::Arg(kind, _) =>
                if kind == CArgType::Long { 0 } else {
                    if kind == CArgType::LongLong { 1 } else {
                        if kind == CArgType::ULongLong { 2 } else { -1 }
                    }
                },
        },
    }
}

function first_or<T: Packable>(args: List<VarArg>, fallback: T) -> T {
    match args {
        List::Nil => fallback,
        List::Cons(arg, _) => match arg {
            VarArg::Arg(_, payload) => match payload {
                pack<T>(value) => value,
                _ => fallback,
            },
        },
    }
}

extern long pick(int32 code, long fallback, ...args) {
    requires 0 <= code;
    requires code == argument_code(args);
    requires stdarg::well_typed(args);
    ensures result == first_or(args, fallback);
}

long from_long(long x) { ensures result == x; }
long from_long_long(long long x) { ensures result == x; }
long from_unsigned(unsigned long long x) { ensures result == 99i64; }
```

```expect
pass
```
