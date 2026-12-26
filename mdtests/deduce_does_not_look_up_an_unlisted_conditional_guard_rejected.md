# `deduce` does not look up an unlisted conditional guard

`c == 1` holds, but it decides the `if` and is not in the list.

```click
theorem c(y: int32, x: int64, c: int32) {
    requires c == 1;
    requires to_integer(if c == 1 { y } else { x }) == 5;
    ensures y == 5 by { deduce(to_integer(if c == 1 { y } else { x }) == 5); }
}
```

```expect
fail: `deduce` could not prove the current goal
```
