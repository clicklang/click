# A guard under a binder with another name still bounds the measure

Only a binder that reuses the measure's name hides it. The guard below is
written under a `let` and still speaks of the parameter.

```click
function f(n: int32) -> Integer
    decreases n
{
    let m: int32 = 2;
    if n > 0 { f(n - 1) + to_integer(m) } else { 0 }
}

theorem f_at_one() {
    ensures f(1) == 2 by {
        reveal(f(1));
        reveal(f(0));
        close();
    }
}
```

```expect
pass
```
