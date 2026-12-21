# The type tag must come from the operand

```click
function forge(k: type, value: int32) -> any {
    pack(k, value)
}
```

```expect
fail: expected `)`, got `,`
```
