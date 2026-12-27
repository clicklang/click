# Extraction into a signed let cannot select an overflow policy

```click
theorem bad<T: intn>(x: T, y: T) {
    let s: T = x + y;
    ensures s == s;
}
```

```expect
fail: needs a named operation
```
