# An explicit signed int32 `deduce`

```click quick-solve
theorem signed_int32_deduce_surface(x: int32) {
    requires x <= 1;
    ensures x <= 1 by {
        deduce(x <= 1);
    }
}
```

```expect
pass
```
