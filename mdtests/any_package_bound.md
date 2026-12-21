# An unconstrained parameter may not be packed

```click
function bad<T>(x: T) -> any { pack(x) }
```

```expect
fail: T: Packable
```
