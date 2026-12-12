# A nonempty fold cannot unfold to its initial value

```click
function tally(lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + 1 })
}
theorem false_empty_tally(lo: int32, hi: int32) {
    requires 0 <= lo;
    requires lo < hi;
    ensures tally(lo, hi) == 0 by {
        apply(integer_range_fold_append(tally(lo, hi - 1)));
        rewrite(tally(lo, hi), tally(lo, hi - 1) + 1);
        close();
    }
}
```

```expect
fail: could not establish `(tally(lo, (hi - 1)) + 1) == 0`
```
