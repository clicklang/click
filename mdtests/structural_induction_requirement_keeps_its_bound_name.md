# A match binding is not captured by a theorem requirement's quantifier

In the `Cons` arm the requirement holds at `L::Cons(h, t)`, where `h` is the
arm's field and not the `h` the requirement's `exists` binds. Reading the
field as the bound name would make the requirement false, and prove that every
such list is empty.

```click
spec enum L { Nil, Cons(int32, L) }

function head(a: L) -> int32 {
    match a {
        L::Nil => 0,
        L::Cons(first, rest) => first,
    }
}

theorem every_list_is_empty(xs: L) {
    requires exists (h: int32) { head(xs) != h };
    ensures xs == L::Nil by {
        let ih = induct(xs);
        match xs {
            L::Nil => { close(); }
            L::Cons(h, t) => {
                let w = obtain(exists (h: int32) { head(L::Cons(h, t)) != h });
                reveal(head(L::Cons(w, t)));
                have w != w by close();
                close();
            }
        }
    }
}
```

```expect
fail: required existential fact is not available
```
