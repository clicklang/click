# Two rigid type parameters can have the same instance

```click
theorem different<T, U>(x: T, y: U) {
    ensures type(T) != type(U) by close();
}
```

```expect
fail: `close()` failed
```
