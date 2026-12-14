# A named fold over an empty range equals its initial value

Reveal the call and apply the empty-range theorem with the same step
function. The known endpoint order discharges its guard.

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
        reveal(icount(p, lo, hi, x));
        apply(click::fold::int32_empty(lo, hi, 0, |acc: Integer, k: int32| -> Integer {
            acc + to_integer(if p[k] == x { 1 } else { 0 })
        }));
        close();
    }
}
```

```expect
pass
```
