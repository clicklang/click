# Independent unsigned parameters do not unify

```click
function invalid<T: uintn, U: uintn>(x: T, y: U) -> T { x + y }
```

```expect
fail: arithmetic needs
```
