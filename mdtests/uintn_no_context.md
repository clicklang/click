# A rigid operand alone does not select modular arithmetic for a let

```click
theorem unknown<T: uintn>(x: T) {
    let y = x + 1;
    ensures y == y;
}
```

```expect
fail: `let y: T = ...;` for wrapping arithmetic
```
