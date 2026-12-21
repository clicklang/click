# A variadic contract reads a string through its first variable argument

The fixed argument supplies a view of the string. The first variable
argument points into it. The contract reads through the extracted pointer,
including when the offset selects the terminating zero.

```c filename=first.c
int first_byte(const char *base, ...);

int second_byte(const char *s) {
    return first_byte(s, s + 1);
}
```

```click
import click::c::string;
verifying "first.c";

function text(args: List<VarArg>) -> uint8* {
    match args {
        List::Nil => 0,
        List::Cons(head, tail) => match head {
            VarArg::Arg(kind, payload) =>
                if kind == CArgType::CharPtr or kind == CArgType::ConstCharPtr {
                    match payload {
                        pack<uint8*>(p) => p,
                        _ => 0,
                    }
                } else { 0 },
        },
    }
}

extern int first_byte(const char *base, ...args) {
    let n: uint64;
    let offset: uint64;
    requires offset <= n;
    views string::cstr_at(base, n);
    requires text(args) == (base + offset) as (const uint8 *);
    ensures result == text(args)[0] as int32;
}

int second_byte(const char *s) {
    let n: uint64;
    requires n > 0u64;
    views string::cstr_at(s, n);
    ensures result == (s[1] as uint8) as int32;
} by { step(first_byte, { n: n, offset: 1u64 }); }
```

```expect
pass
```
