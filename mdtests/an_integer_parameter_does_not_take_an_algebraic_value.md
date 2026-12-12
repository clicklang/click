# An Integer parameter does not take an algebraic value

`inc` takes a mathematical Integer. A `Step` is not one. This used to stop
with "internal error: elaboration could not type this Integer term"; it is
now a type error.

```click
spec enum Step { Next(int32), Stay(int32), }

function inc(n: Integer) -> Integer { n + 1 }

theorem a_step_is_not_an_integer(s: Step) {
    ensures inc(s) == 1;
}
```

```expect
fail: function `inc` argument 0 expects Integer, got algebraic Step
```
