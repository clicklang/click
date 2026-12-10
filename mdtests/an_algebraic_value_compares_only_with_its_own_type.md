# An algebraic value compares only with its own type

`s` is a `Step`, and `1` and `a` are C values. A comparison of the two used
to stop in lowering; it is now a type error.

```click
spec enum Step { Next(int32), Stay(int32), }

theorem a_step_is_not_a_number(a: int32, s: Step) {
    ensures s == a;
}
```

```expect
fail: a comparison of algebraic Step with int32
```
