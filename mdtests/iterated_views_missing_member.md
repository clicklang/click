# The second string in a view family also needs read authority

```c filename=show.c
int show(int n, ...);
int run(const char *s, const char *t, int k) { return show(k, s, t); }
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
                VarArg::CharPtr(p) => p,
                VarArg::Int(i0) => 0,
                VarArg::UInt(i0) => 0,
                VarArg::Long(i0) => 0,
                VarArg::ULong(i0) => 0,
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
int run(const char *s, const char *t, int k) {
    views string::cstr_at(s, 1u64);
    requires 0 <= k;
    requires k <= 2;
    ensures result == k;
} by {
    have item(List::Cons(
            VarArg::CharPtr(s as (const uint8 *)),
            List::Cons(VarArg::CharPtr(t as (const uint8 *)), List::Nil)
        ), 0) == s as (const uint8 *)
        and item(List::Cons(
            VarArg::CharPtr(s as (const uint8 *)),
            List::Cons(VarArg::CharPtr(t as (const uint8 *)), List::Nil)
        ), 1) == t as (const uint8 *) by { close(); }
    step();
}
```

```expect
fail: cannot supply `views cstr_at(item(
```
