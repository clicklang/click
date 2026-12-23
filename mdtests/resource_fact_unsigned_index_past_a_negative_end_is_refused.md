# A resource fact's signed range end must be proved nonnegative

`x < (n as uint32)` holds for small `x` at `n == -1`, where `p[0..n]` has no
cells.

```click
resource holds_five(p: int32*, n: int32, x: uint32) {
    owns p[0..n];
    fact x < (n as uint32);
    fact p[x] == 5;
}

theorem unused(x: int32) {
    ensures x == x by { close(); };
}
```

```expect
fail: resource `holds_five` fact reads `p[x]` without a covering contained memory resource
```
