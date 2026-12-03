# arithmetic requires every listed premise exactly

```click
theorem omitted_bound(n: int32) {
    ensures 0 <= n - 2 by {
        deduce(
            1 < n
        );
    }
}
```

```expect
fail: deduce` premise 0 is not exactly available
```
