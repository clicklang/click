# A static query still needs an arithmetic domain

```click
theorem query(x: uint32) {
    ensures type_of(x + 1) == type(uint32);
}
```

```expect
fail: write `(x + 1 : Integer)` for exact arithmetic or `(x + 1 : uint32)` for machine arithmetic
```
