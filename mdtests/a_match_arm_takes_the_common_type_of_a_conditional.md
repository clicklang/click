# A match arm takes the common type of a conditional

The `if` joins its `int32` and `int64` arms at `int64`, the type of the other
arm of the `match`.

```click
spec enum O { N, S }

theorem c(x: int32, y: int64, o: O) {
    requires y == (x as int64);
    ensures (match o { O::N => (if 1 == 1 { x } else { y }), O::S => y }) == y by {
        match o {
            O::N => { close(); }
            O::S => { close(); }
        }
    }
}
```

```expect
pass
```
