# A payload is not a structural decrease

```click
function loop_forever(a: any) -> int32
    decreases a
{
    match a {
        pack<any>(value) => loop_forever(value),
        _ => 0,
    }
}
```

```expect
fail: must pass a recursive field structurally below
```
