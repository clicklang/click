# A quantified theorem requirement specializes to the constructor of an arm

The requirement's `exists` and the arm both bind `h`. Inside the arm the
requirement is still about the field `h`, so its witness differs from it.

```click
spec enum L { Nil, Cons(int32, L) }

function head(a: L) -> int32 {
    match a {
        L::Nil => 0,
        L::Cons(first, rest) => first,
    }
}

theorem some_value_differs_from_the_head(xs: L) {
    requires exists (h: int32) { head(xs) != h };
    ensures exists (k: int32) { k != head(xs) } by {
        let ih = induct(xs);
        match xs {
            L::Nil => {
                let w = obtain(exists (h: int32) { head(L::Nil) != h });
                witness(w);
                close();
            }
            L::Cons(h, t) => {
                let w = obtain(exists (k: int32) { head(L::Cons(h, t)) != k });
                witness(w);
                close();
            }
        }
    }
}
```

```expect
pass
```
