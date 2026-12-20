# An invalid conjunct label reports its own error

```click
theorem invalid(x: int32, y: int32) {
    requires x > 0 and y > 0;
    ensures x > 0 and y > 0 by {
        all {
            0 < unknown => { close(); }
            y > 0 => { close(); }
        }
    }
}
```

```expect
fail: unbound variable `unknown`
```
