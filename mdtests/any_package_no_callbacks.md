# A function space cannot be embedded in any

```click
function bad(f: fn(int32) -> Prop) -> any {
    pack(f)
}
```

```expect
fail: not Packable
```
