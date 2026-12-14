# A named goal does not excuse an unavailable premise

```click
predicate positive(x: int32) { x > 0 }
predicate negative(x: int32) { x < 0 }

theorem missing(x: int32) {
    requires positive(x);
    ensures positive(x) by {
        have h: positive(x);
        deduce(h, negative(x));
    }
}
```

```expect
fail: premise 1 is not exactly available
```
