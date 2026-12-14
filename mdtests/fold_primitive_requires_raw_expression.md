# A primitive range law requires a raw fold

```click
function tally(lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + 1 })
}
theorem append_tally(lo: int32, hi: int32) {
    requires 0 <= lo;
    requires lo < hi;
    ensures tally(lo, hi) == tally(lo, hi - 1) + 1 by {
        apply(integer_range_fold_append(tally(lo, hi - 1)));
        close();
    }
}
```

```expect
fail: requires one Integer range-fold argument
```
