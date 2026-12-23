# A fold inside its own callback keeps both items

The callback of the outer `total` reads the outer item from inside the inner
`total`. The nested folds equal the same folds written out with distinct
names, and their values at small bounds agree. The false neighbor is
`mdtests/a_fold_inside_its_own_callback_does_not_capture_the_outer_item.md`.

```click
function total(n: int32, f: fn(int32) -> int32) -> int32 {
    (0..n).fold(0, |acc: int32, k: int32| -> int32 { acc ^ f(k) })
}

theorem the_outer_item(m: int32, n: int32) {
    ensures total(m, |x: int32| -> int32 { total(n, |y: int32| -> int32 { x }) })
        == (0..m).fold(0, |a: int32, i: int32| -> int32 {
            a ^ (0..n).fold(0, |b: int32, j: int32| -> int32 { b ^ i })
        }) by {
        close();
    }
}

theorem the_inner_item(m: int32, n: int32) {
    ensures total(m, |x: int32| -> int32 { total(n, |y: int32| -> int32 { y }) })
        == (0..m).fold(0, |a: int32, i: int32| -> int32 {
            a ^ (0..n).fold(0, |b: int32, j: int32| -> int32 { b ^ j })
        }) by {
        close();
    }
}

theorem small_bounds() {
    ensures total(2, |x: int32| -> int32 { total(3, |y: int32| -> int32 { x }) }) == 1 by {
        close();
    }
    ensures total(2, |x: int32| -> int32 { total(3, |y: int32| -> int32 { y }) }) == 0 by {
        close();
    }
}
```

```expect
pass
```
