# A parameter absent from the arguments still needs its bound

```click
function phantom<T: uintn>() -> type { type(T) }
function missing<U: Packable>() -> type { phantom<U>() }
```

```expect
fail: U: uintn
```
