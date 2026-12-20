# A nonempty fold proves its guards through ordinary obligations

```click
function tally(lo: uint64, hi: uint64) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + 1 })
}

theorem tally_append(lo: uint64, hi: uint64) {

    requires lo < hi;
    ensures tally(lo, hi) == tally(lo, hi - 1u64) + 1 by {
        reveal(tally(lo, hi - 1u64));
        reveal(tally(lo, hi));
        apply(click::fold::uint64_last(lo, hi, 0, |a: Integer, i: uint64| -> Integer { a + 1 }));
        close();
    }
}
```

```expect
pass
```
