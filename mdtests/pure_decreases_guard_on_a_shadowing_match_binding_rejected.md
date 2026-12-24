# A guard on a shadowing match binding does not bound the measure

The guard `n > 0` is written in the arm, so it speaks of the constructor's
field. It says nothing about the parameter: `f(1, Wrapped::Wrap(2))` calls
itself, and the definition gives an equation that no value satisfies.

```click
spec enum Wrapped { Wrap(int32) }

function f(n: int32, wrapped: Wrapped) -> int32
    decreases n
{
    match wrapped {
        Wrapped::Wrap(n) => if n > 0 {
            if f(n - 1, wrapped) == 0 { 1 } else { 0 }
        } else { 0 },
    }
}

theorem contradictory() {
    ensures f(1, Wrapped::Wrap(2)) ==
        (if 2 > 0 { if f(1, Wrapped::Wrap(2)) == 0 { 1 } else { 0 } } else { 0 }) by {
        reveal(f(1, Wrapped::Wrap(2)));
        close();
    }
}
```

```expect
fail: must pass a nonnegative decreases measure strictly smaller than `n`
```
