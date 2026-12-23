# A written type argument cannot widen a variable

```click
function first<T>(a: T, b: T) -> T { a }
theorem bad(x: uint32) { ensures type_of(first<uint64>(1, x)) == type(uint64); }
```

```expect
fail: type parameter `T` is both uint64 and uint32
```
