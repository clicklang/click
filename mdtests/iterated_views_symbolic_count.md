# A covering interval supplies every requested view, and an empty interval needs none

```c filename=show.c
int show(int n, ...);
int literal(const char *s) { return show(2, s, "x"); }
int empty(void) { return show(0); }
int run(const char *s, int k) { return show(k, s, s); }
```
```click
import click::c::string;
verifying "show.c";

function item(args: List<VarArg>, i: int32) -> uint8* decreases i {
    match args {
        List::Nil => 0,
        List::Cons(head, tail) => if i > 0 {
            item(tail, i - 1)
        } else {
            match head {
                VarArg::Arg(kind, payload) =>
                    if kind == CArgType::CharPtr or kind == CArgType::ConstCharPtr {
                        match payload {
                            pack<uint8*>(p) => p,
                            _ => 0,
                        }
                    } else { 0 },
            }
        },
    }
}

extern int show(int n, ...args) {
    forall (i: int32) where 0 <= i and i < n {
        views string::cstr_at(item(args, i), 1u64);
    }
    ensures result == n;
}
int run(const char *s, int k) {
    views string::cstr_at(s, 1u64);
    requires 0 <= k;
    requires k <= 2;
    ensures result == k;
} by {
    have item(List::Cons(
            VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
            List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List::Nil)
        ), 0) == s as (const uint8 *)
        and item(List::Cons(
            VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
            List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List::Nil)
        ), 1) == s as (const uint8 *) by { close(); }
    step();
}

int literal(const char *s) {
    views string::cstr_at(s, 1u64);
    ensures result == 2;
} by {
    have item(List::Cons(
            VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
            List::Cons(VarArg::Arg(CArgType::CharPtr, pack(literal.string_literal(0) as (uint8 *))), List::Nil)
        ), 0) == s as (const uint8 *)
        and item(List::Cons(
            VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
            List::Cons(VarArg::Arg(CArgType::CharPtr, pack(literal.string_literal(0) as (uint8 *))), List::Nil)
        ), 1) == literal.string_literal(0) as (uint8 *) by { close(); }
    step();
}

int empty() { ensures result == 0; }
```

```expect
pass
```
