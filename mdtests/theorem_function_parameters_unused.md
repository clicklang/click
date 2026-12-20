# An unused function argument must still have the declared result

```click
theorem unused(f: fn(int32) -> int32) {
    ensures true;
}
theorem test() {
    ensures true by { apply(unused(|i: int32| -> int32 { true })); }
}
```

```expect
fail: lambda result expects int32, got Bool
```
