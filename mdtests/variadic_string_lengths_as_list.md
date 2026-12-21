# A variadic call borrows two strings with lengths supplied as a list

The assumed `show` contract counts only the string bytes for this call shape.
The numeric argument occupies slot zero. The string views at slots one
and two use the caller's length list, indexed from zero.

```c filename=show.c
int show(const char *fmt, ...);
int run(const char *s, const char *t) { return show("%u%s%s", 7u, s, t); }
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

function nth(lengths: List<uint64>, i: int32) -> uint64 decreases i {
    match lengths {
        List::Nil => 0u64,
        List::Cons(n, rest) => if i > 0 { nth(rest, i - 1) } else { n },
    }
}

extern int show(const char *fmt, ...args) {
    let lengths: List<uint64>;
    forall (i: int32) where 0 <= i and i < 2 {
        views string::cstr_at(item(args, i + 1), nth(lengths, i));
    }
    ensures result == (nth(lengths, 0) + nth(lengths, 1)) as int32;
}
int run(const char *s, const char *t) {
    views string::cstr_at(s, 1u64);
    views string::cstr_at(t, 2u64);
    ensures result == 3;
} by {
    have nth(List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Nil)), 0) == 1u64 by { close(); }
    have nth(List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Nil)), 1) == 2u64 by { close(); }
    have item(List::Cons(
            VarArg::Arg(CArgType::UInt, pack(7u32)),
            List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
                List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(t as (const uint8 *))), List::Nil))
        ), 1) == s as (const uint8 *) by { close(); }
    have item(List::Cons(
            VarArg::Arg(CArgType::UInt, pack(7u32)),
            List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(s as (const uint8 *))),
                List::Cons(VarArg::Arg(CArgType::ConstCharPtr, pack(t as (const uint8 *))), List::Nil))
        ), 2) == t as (const uint8 *) by { close(); }
    step(show, { lengths: List<uint64>::Cons(1u64, List<uint64>::Cons(2u64, List<uint64>::Nil)) });
}
```

```expect
pass
```
