# Check a guard even when a query does not execute either branch

```click
theorem undeclared_guard(i: int32) {
    ensures i == i by {
        have type_of((if missing(i) { 2 } else { 3 } : int32)) == type(int32);
        close();
    }
}
```

```expect
fail: predicate call `missing` is not supported
```
