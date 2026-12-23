# A quantifier does not read a shadowed datatype parameter

The inner `x` and `y` are bytes, so the conclusion says that all bytes are
equal. It verified while a binder of a C type left the datatype parameters
of the same names readable: `x == y` was then the requirement.

```click
spec enum Pair {
    Empty,
    Both(int32, int32),
}

theorem all_bytes_are_equal(x: Pair, y: Pair) {
    requires x == y;
    ensures forall (x: uint8) { forall (y: uint8) { x == y } } by {
        intro() {
            intro() {
                close();
            }
        }
    }
}
```

```expect
fail: could not establish `x == y`
```
