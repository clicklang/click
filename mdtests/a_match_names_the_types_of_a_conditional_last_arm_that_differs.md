# A `match` names the types of two arms that differ

The `if` joins `int32` and `uint32` at `uint32`, and a `match` converts no arm.

```click
spec enum O { N, S }

theorem c(x: int32, y: uint32, o: O) {
    ensures (match o { O::S => x, O::N => (if 1 == 1 { x } else { y }) }) == x;
}
```

```expect
fail: match for `O` has incompatible arm result types int32 and uint32
```
