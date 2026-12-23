# A typed operand still conflicts before a bare numeral

```click
function first<T>(a: T, b: T) -> T { a }
theorem bad(x: uint32) { ensures type_of(first<uint64>(x, 1)) == type(uint64); }
```

```expect
fail: type parameter `T` is both uint64 and uint32
```
