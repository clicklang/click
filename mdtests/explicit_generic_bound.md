# Even a phantom argument must meet its declared bound

```click
function hidden<T: Packable>() -> int32 { 0 }
theorem bad<U>() { ensures hidden<U>() == 0; }
```

```expect
fail: U: Packable
```
