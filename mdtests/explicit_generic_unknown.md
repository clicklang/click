# A phantom type must still name a declared type

```click
function hidden<T>() -> int32 { 0 }
theorem bad() { ensures hidden<List<Missing>>() == 0; }
```

```expect
fail: unknown algebraic datatype `Missing`
```
