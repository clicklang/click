# A checked opposite condition does not establish the wrong branch

```click
theorem wrong(xs: List<int32>, ys: List<int32>) {
    requires not(xs == ys);
    ensures (if xs == ys { 1 } else { 0 }) == 1 by {
        deduce(not(xs == ys));
    }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
