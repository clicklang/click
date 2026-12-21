# Packaging requires a declared operand even in an unused function

```click
function bad() -> any {
    pack(phantom)
}
```

```expect
fail: unknown operand `phantom`
```
