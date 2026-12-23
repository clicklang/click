# A fold inside its own callback does not capture the outer item

`total` is applied inside the callback of another `total`, so one written fold
is evaluated inside itself. The inner fold used to bind the variable that the
outer item `x` already held, and the two sides below lowered to one term. They
differ at `m = 2`, `n = 3`: the left side is `1`, the right side is `0`.

```click
function total(n: int32, f: fn(int32) -> int32) -> int32 {
    (0..n).fold(0, |acc: int32, k: int32| -> int32 { acc ^ f(k) })
}

theorem outer_item_is_the_inner_item(m: int32, n: int32) {
    ensures total(m, |x: int32| -> int32 { total(n, |y: int32| -> int32 { x }) })
        == total(m, |x: int32| -> int32 { total(n, |y: int32| -> int32 { y }) }) by {
        close();
    }
}
```

```expect
fail: goal: (0..m).fold(0, |acc, k| { acc ^ (0..n).fold(0, |k2, k3| { k ^ k2 }) }) == (0..m).fold(0, |acc, k| { acc ^ (0..n).fold(0, |k2, k3| { k2 ^ k3 }) })
```
