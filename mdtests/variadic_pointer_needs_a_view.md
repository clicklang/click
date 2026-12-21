# Passing a character pointer through `...` grants no read permission

The first variable argument equals the base, but the caller lacks the
string view required to read that byte.

```c filename=no_view.c
int first_byte(const char *base, ...);

int read_first(const char *s) {
    return first_byte(s, s);
}
```

```click
import click::c::string;
verifying "no_view.c";

extern int first_byte(const char *base, ...args) {
    let n: uint64;
    views string::cstr_at(base, n);
    requires args == List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(base as (const uint8 *))), List::Nil);
    ensures result == (base[0] as uint8) as int32;
}

int read_first(const char *s) {
    let n: uint64;
    ensures true;
} by { step(first_byte, { n: n }); }
```

```expect
fail: cannot supply `views cstr_at(s, n)`
```
