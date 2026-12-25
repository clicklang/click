# A guard on a shadowing lambda parameter does not bound the measure

As in `pure_decreases_guard_on_a_shadowing_binder_rejected.md`, with the guard
inside a lambda that is applied to `2`.

```click
function f(n: int32) -> Integer
    decreases n
{
    (|n: int32| -> Integer { if n > 0 { f(n - 1) + 1 } else { 0 } })(2)
}

theorem absurd() {
    ensures 0 == 1 by {
        reveal(f(1));
        have f(1) == f(1) + 1 by { close(); }
        have 0 == 1 by { deduce(f(1) == f(1) + 1); }
        close();
    }
}
```

```expect
fail: must pass a nonnegative decreases measure strictly smaller than `n`
```
