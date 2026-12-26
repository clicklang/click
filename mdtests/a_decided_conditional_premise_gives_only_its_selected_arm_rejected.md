# A decided conditional premise gives only its selected arm

The guard selects `x`, so nothing is known about `y`.

```click
theorem c(y: int32, x: int64, c: int32) {
    requires c != 1;
    requires to_integer(if c == 1 { y } else { x }) == 5;
    ensures y == 5 by { close(); }
}
```

```expect
fail: could not establish `y == 5`
```
