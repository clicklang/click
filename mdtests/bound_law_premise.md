# An instance cannot add a premise to a law

```click
bound Stable<T> {
    law same(x: T) { ensures x == x; }
}
theorem partial(x: int32) {
    requires x > 0;
    ensures x == x;
}
instance Stable<int32> { law same = partial; }
```

```expect
fail: does not establish law `Stable::same`
```
