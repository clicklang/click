# A conditional refuses an Integer branch beside a C branch

An `if` whose branches are a mathematical Integer and a C value has no single
type: Click does not convert between the two implicitly. Validation refuses it,
as it refuses a `match` whose arms mix the two, instead of lowering the Integer
branch as a C value.

```click
theorem mixed_branches(b: Integer, x: int32) {
    ensures (if b > 0 { x } else { b }) == (if b > 0 { x } else { b }) by {
        close();
    }
}
```

```expect
fail: conditional branches mix mathematical Integer and C values
```
