# A change of initial value invalidates a prefix equation

The one-element range starts at one while the empty range starts at
zero. The append law keeps the initial value fixed.

```click
function seeded(hi: int32) -> Integer {
    (0..hi).fold(to_integer(hi), |acc, k| { acc + to_integer(k) })
}

theorem reject_changed_seed() {
    ensures seeded(1) == seeded(0) by {
        close();
    }
}
```

```expect
fail: could not establish `seeded
```
