# Distinct binders may have equal instances and payloads

```click
theorem unsound<T: Packable, U: Packable>(x: T, y: U) {
    ensures pack(x) != pack(y);
}
```

```expect
fail: could not establish
```
