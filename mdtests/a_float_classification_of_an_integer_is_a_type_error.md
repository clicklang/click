# A float classification of an Integer is a type error

`isfinite` classifies a C float. A mathematical Integer, `to_integer(a)`,
is not one. This used to stop with "internal error: elaboration could not
type this classified operand"; it is now a type error.

```click
theorem an_integer_is_not_classified(a: int32) {
    ensures isfinite(to_integer(a));
}
```

```expect
fail: float classification expects a float expression in ensures clause in theorem `an_integer_is_not_classified`, got Integer
```
