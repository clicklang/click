# An Integer parameter does not take a C value

`inc` takes a mathematical Integer, and `a` is an `int32`: the conversion
is written, `inc(to_integer(a))`. The type check now says so where the
clause is checked, instead of leaving it to lowering.

```click
function inc(n: Integer) -> Integer { n + 1 }

theorem a_c_value_is_converted(a: int32) {
    requires a == 0;
    ensures inc(a) == 1;
}
```

```expect
fail: function `inc` argument 0 expects Integer, got int32
```
