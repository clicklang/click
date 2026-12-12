# A raw Integer fold can capture a computed UInt64 endpoint

```click
function tally(lo: uint64, hi: uint64) -> Integer {
    (lo..hi).fold(to_integer(0), |acc, k| { acc + 1 })
}

theorem tally_append(lo: uint64, hi: uint64) {
    requires lo < hi;
    ensures tally(lo, hi) == tally(lo, hi - 1u64) + 1 by {
        reveal(tally(lo, hi - 1u64));
        reveal(tally(lo, hi));
        apply(integer_range_fold_append((lo..hi - 1u64).fold(to_integer(0), |acc, k| { acc + 1 })));
        close();
    }
}
```

```expect
pass
```
