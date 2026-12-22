# Overlapping string views can use a computed pointer and length

```c filename=show.c
int show(int n, ...);
int run(const char *s) { return show(2, s, s); }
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

function length(i: int32) -> uint64 { 1u64 }

extern int show(int n, ...args) {
    forall (i: int32) where 0 <= i and i < n {
        views string::cstr_at(item(args, i), length(i));
    }
    requires n == 2;
    ensures result == item(args, 1)[0] as int32;
}
int run(const char *s) {
    views string::cstr_at(s, 1u64);
    ensures result == (s[0] as uint8) as int32;
} by {
    have item(List::Cons(
            VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
            List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List::Nil)
        ), 0) == s as (const uint8 *)
        and item(List::Cons(
            VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
            List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))), List::Nil)
        ), 1) == s as (const uint8 *) by { close(); }
    have length(0) == 1u64 by { close(); }
    have length(1) == 1u64 by { close(); }
    step();
}
```

```expect
pass
```
