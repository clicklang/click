# A quantified variable that shadows the measure cannot carry the descent

The quantifier ranges over every `n`, so `f(n - 1)` under it includes `f(1)`
in the body of `f(1)`.

```click
function f(n: int32) -> int32
    decreases n
{
    if n <= 0 {
        0
    } else {
        if exists (n: int32) { n == 2 and f(n - 1) == 0 } { 1 } else { 0 }
    }
}

theorem trivial() {
    ensures 0 == 0 by close();
}
```

```expect
fail: must pass a nonnegative decreases measure strictly smaller than `n`
```
