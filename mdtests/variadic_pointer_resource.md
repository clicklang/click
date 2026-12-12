# A variadic contract reads a string through its first argument

```c filename=first.c
int first_byte(int count, ...);

int read_first(const char *s) {
    return first_byte(1, s);
}

int literal(void) {
    return first_byte(1, "abc");
}
```

```click
import click::c::string;
verifying "first.c";

function text(args: List<VarArg>) -> uint8* {
    match args {
        List::Nil => 0,
        List::Cons(head, tail) => match head {
            VarArg::CharPtr(p) => p,
            VarArg::Int(i) => 0,
            VarArg::UInt(i) => 0,
            VarArg::Long(i) => 0,
            VarArg::ULong(i) => 0,
        },
    }
}

extern int first_byte(int count, ...args) {
    let n: uint64;
    views string::cstr_at(text(args), n);
    ensures result == text(args)[0] as int32;
}

int read_first(const char *s) {
    let n: uint64;
    views string::cstr_at(s, n);
    ensures result == (s[0] as uint8) as int32;
} by {
    have text(List::Cons(VarArg::CharPtr(s as (const uint8 *)), List::Nil)) == s as (const uint8 *) by { close(); }
    step(first_byte, { n: n });
}

int literal() {
    ensures result == 97;
} by {
    have text(List::Cons(
        VarArg::CharPtr(literal.string_literal(0) as (uint8 *)), List::Nil
    )) == literal.string_literal(0) as (uint8 *) by { close(); }
    step(first_byte, { n: 3u64 });
}
```

```expect
pass
```
