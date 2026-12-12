# An Integer argument for a C predicate parameter is a type error

`small` takes an `int32`; an Integer such as `to_integer(a)` is no C value,
so the checker refuses the call, as it refuses one to a `Prop` function.

```click
predicate small(k: int32) { k < 5 }

theorem t(a: int32) {
    ensures small(to_integer(a));
}
```

```expect
fail: predicate `small` argument 0 expects int32, got Integer
```
