# Revealing a function retains its full range-fold equation

```click quick-solve
function icount(p: int32[], lo: int32, hi: int32, x: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| {
        acc + to_integer(if p[k] == x { 1 } else { 0 })
    })
}

theorem icount_defining_equation(p: int32[], lo: int32, hi: int32, x: int32) {
    requires hi >= 0 and viewable(p[lo..hi]);
    ensures icount(p, lo, hi, x) == (lo..hi).fold(0, |acc, k| {
        acc + to_integer(if p[k] == x { 1 } else { 0 })
    }) by {
        reveal(icount(p, lo, hi, x));
        close();
    }
}
```

```expect
pass
```
