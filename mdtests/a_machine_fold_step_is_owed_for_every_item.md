# A machine-valued fold's step is owed for every item

Over a range that is not constant, `k + 1` is owed for each `k` of the range,
where it cannot overflow. A constant range is checked one iteration at a time.

```click
function total(n: int32) -> int32 {
    (0..n).fold((0 : int32), |a, k| { k + 1 })
}

theorem unfolds(n: int32) {
    ensures total(n) == (0..n).fold((0 : int32), |a, k| { k + 1 }) by {
        reveal(total(n));
        close();
    }
}

theorem bounded(n: int32) {
    requires n <= 2147483643;
    ensures defined((0..n).fold((0 : int32), |a, k| { k + 5 }));
}

theorem constant() {
    ensures (0..3).fold((0 : int32), |a, k| { a + 1 }) == 3;
}
```

```expect
pass
```
