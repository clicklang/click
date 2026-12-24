# A law with an unmet requirement cannot be applied

```click
bound Partial<T> {
    law same(x: T, y: T) {
        requires x == y;
        ensures y == x;
    }
}
theorem unjustified<T: Partial>(x: T, y: T) {
    ensures y == x by {
        apply(Partial::same(x, y));
        close();
    }
}
```

```expect
fail: requirement 1
```
