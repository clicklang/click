# A written type argument list must be complete

```click
function pair<T, U>(x: T, y: U) -> T { x }
theorem bad() { ensures pair<uint32>(1, 2) == 1; }
```

```expect
fail: expects 2 type arguments, got 1
```
