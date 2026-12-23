# A phantom parameter still requires a valid type

```click
function hidden<T>() -> int32 { 0 }
theorem bad() { ensures hidden<void>() == 0; }
```

```expect
fail: `void` is not a value type
```
