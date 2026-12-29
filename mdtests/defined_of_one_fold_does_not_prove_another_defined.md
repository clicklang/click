# `defined` of one fold does not prove another defined

The step `a + 1` is owed for the accumulators each fold reaches. Reading it
for one free `a` let the empty fold at `n = 0` prove that `2147483647 + 1`
does not overflow, and with it `0 == 1`.

```click
theorem c(n: int32, m: int32, i: int32) {
    requires defined((0..n).fold((0 : int32), |a, k| { a + 1 }));
    ensures defined((0..m).fold(i, |a, k| { a + 1 }));
}

theorem no() {
    ensures 0 == 1 by { apply(c(0, 1, 2147483647)); close(); }
}
```

```expect
fail: `defined(...)` cannot claim a range fold whose step owes a condition on its accumulator
```
