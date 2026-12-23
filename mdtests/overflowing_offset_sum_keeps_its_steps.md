# An overflowing offset sum keeps its steps

A sum of constant steps that leaves `int64` still equals the same sum written
through another pointer, and a sum that comes back into range folds.

```click
theorem same_steps(p: uint64*, q: uint64*) {
  requires q == p + 576460752303423488u64;
  ensures q + 576460752303423488u64 == p + 576460752303423488u64 + 576460752303423488u64;
}
theorem small_steps(p: uint64*) {
  ensures p + 3u64 + 4u64 == p + 7u64;
}
```

```expect
pass
```
