# A constructor's C field does not take an Integer

`Step::Next` holds an `int32`, so its argument is a C value. A mathematical
Integer, `to_integer(a)` or the result of an Integer function, is not one,
and converting it back is a choice the contract states. This used to stop
with "internal error: elaboration could not type this constructor"; it is
now a type error.

```click
spec enum Step { Next(int32), Stay(int32), }

theorem a_step_of_an_integer(a: int32) {
    ensures Step::Next(to_integer(a)) == Step::Next(1);
}
```

```expect
fail: constructor `Step::Next` argument 0 expects int32, got Integer
```
