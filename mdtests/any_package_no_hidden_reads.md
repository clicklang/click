# A recovered pointer does not carry an array state

```click
function read_hidden(a: any) -> int32 {
    match a {
        pack<int32*>(p) => p[0],
        _ => 0,
    }
}
```

```expect
fail: reads memory without a pointer or array parameter
```
