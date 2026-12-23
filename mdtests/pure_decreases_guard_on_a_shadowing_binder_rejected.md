# A guard on a shadowing binder does not bound the measure

The guard `n > 0` is written under the `let`, so it speaks of the local `n`,
which is always `2`. It says nothing about the parameter, and `f(1)` calls
itself: the definition says `f(1) == f(1) + 1`.
`pure_decreases_shadowed_binder_rejected.md` covers a guard written outside
the binder.

```click
function f(n: int32) -> Integer
    decreases n
{
    let n: int32 = 2;
    if n > 0 { f(n - 1) + 1 } else { 0 }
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
