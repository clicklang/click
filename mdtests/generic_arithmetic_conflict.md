# A type-fixed argument still constrains the same parameter

```click
function first<T>(a: T, b: T) -> T { a }

theorem conflicting(x: uint32, y: int32) {
    ensures type_of(first((x + 1 : uint32), y)) == type(uint32);
}
```

```expect
fail: type parameter `T` is both uint32 and int32
```
