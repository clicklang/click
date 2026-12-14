# A named fold over an empty range equals its initial value

The closer reveals the call and applies the empty-range theorem using
the known endpoint order.

```click quick-solve
function icount(p: int32[], lo: int32, hi: int32, x: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| {
        acc + to_integer(if p[k] == x { 1 } else { 0 })
    })
}

theorem icount_of_an_empty_range(p: int32[], lo: int32, hi: int32, x: int32) {
    requires hi <= lo;
    requires hi >= 0 and viewable(p[lo..hi]);
    ensures icount(p, lo, hi, x) == 0 by {
        close();
    }
}
```

```expect
pass
```
