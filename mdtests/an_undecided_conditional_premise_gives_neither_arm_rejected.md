# An undecided conditional premise gives neither arm

Nothing decides `c == 1`, so the premise can be about `x`.

```click
theorem c(y: int32, x: int64, c: int32) {
    requires to_integer(if c == 1 { y } else { x }) == 5;
    ensures y == 5 by { close(); }
}
```

```expect
fail: could not establish `y == 5`
```
