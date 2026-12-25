# A lambda parameter that shadows the measure cannot carry the descent

The lambda's `n` is `2` when it is applied, so `f(n - 1)` is `f(1)` again and
the definition says `f(1) == f(1) + 1`. The measure names the function's
parameter, and a lambda parameter with the same spelling is another variable.
`pure_decreases_shadowed_binder_rejected.md` covers fold and `let` binders.

```click
function f(n: int32) -> Integer
    decreases n
{
    if n <= 0 { 0 } else { (|n: int32| -> Integer { f(n - 1) + 1 })(2) }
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
