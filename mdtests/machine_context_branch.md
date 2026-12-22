# Both arms are checked even in a static query

```click
theorem invalid(x: uint32, z: int32) {
    ensures type_of((if x == x { x } else { z } : uint32)) == type(uint32);
}
```

```expect
fail: has type `int32`
```
