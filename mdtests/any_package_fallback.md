# A typed match must have a fallback

```click
function bad(a: any) -> int32 {
    match a { pack<int32>(x) => x, }
}
```

```expect
fail: a typed match requires a final
```
