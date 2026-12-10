# `to_integer` of an algebraic value is a type error

`to_integer` converts a machine integer or a `Nat`. A comparison of the
Integer `to_integer(a)` with `Step::Next(1)` reads the constructor as
`to_integer(Step::Next(1))`, which converts neither. The type check of an
Integer comparison did not type its operands, and this stopped in lowering;
it is now a type error.

```click
spec enum Step { Next(int32), Stay(int32), }

theorem an_integer_is_not_a_step(a: int32) {
    ensures to_integer(a) == Step::Next(1);
}
```

```expect
fail: to_integer expects a machine integer or Nat, got Step
```
