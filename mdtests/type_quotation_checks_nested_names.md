# A nested type must resolve even if it occurs only in a quotation

```click
function invalid() -> type {
    type(List<Missing>)
}
```

```expect
fail: unknown algebraic datatype `Missing`
```
