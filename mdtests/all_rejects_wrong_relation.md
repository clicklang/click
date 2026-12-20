# Exchanging operands must preserve strictness

```click
theorem mismatch(x: int32, y: int32) {
    requires x < y and x > 0;
    ensures x < y and x > 0 by {
        all {
            y >= x => { close(); }
            x > 0 => { close(); }
        }
    }
}
```

```expect
fail: `all` is missing an arm for this conjunct
```
