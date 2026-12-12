# An Integer argument for a C function parameter is a type error

`id` takes an `int32`; an Integer such as `to_integer(a)` is no C value, so
the checker refuses the call, also in a theorem with an algebraic parameter.

```click
spec enum Step { Next(int32), Stay(int32), }
function id(k: int32) -> int32 { k }

theorem t(a: int32, s: Step) {
    ensures id(to_integer(a)) == a;
}
```

```expect
fail: function `id` argument 0 expects int32, got Integer
```
