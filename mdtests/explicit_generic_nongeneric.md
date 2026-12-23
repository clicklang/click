# An ordinary declaration takes no type arguments

```click
function single(x: int32) -> int32 { x }
theorem bad() { ensures single<int32>(1) == 1; }
```

```expect
fail: expects 0 type arguments, got 1
```
