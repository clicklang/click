# A total observation cannot be used as a payload

```click
function bad(a: any) -> int32 { unpack<int32>(a) }
```

```expect
fail: of type Option<int32>
```
