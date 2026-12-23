# A guard on a shadowing fold binder does not bound the measure

The guard `n > 0` is written in the fold's body, so it speaks of the range's
item, which is always `2`. It says nothing about the parameter, and `f(1)`
calls itself.

```click
function f(n: int32) -> Integer
    decreases n
{
    (2..3).fold(0, |acc: Integer, n: int32| -> Integer {
        if n > 0 { f(n - 1) + 1 } else { 0 }
    })
}

theorem absurd() {
    ensures 0 == 1 by {
        reveal(f(1));
        apply(integer_range_fold_append((2..2).fold(0, |acc: Integer, n: int32| -> Integer {
            if n > 0 { f(n - 1) + 1 } else { 0 }
        })));
        have (2..3).fold(0, |acc: Integer, n: int32| -> Integer {
            if n > 0 { f(n - 1) + 1 } else { 0 }
        }) == f(1) + 1 by { close(); }
        have f(1) == f(1) + 1 by { close(); }
        have 0 == 1 by { deduce(f(1) == f(1) + 1); }
        close();
    }
}
```

```expect
fail: must pass a nonnegative decreases measure strictly smaller than `n`
```
