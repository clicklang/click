# An annotated literal sum supplies a type during generic inference

```click
function first<T>(a: T, b: T) -> T { a }

theorem conflict(a: uint8) {
    ensures type_of(first((1 + 2 : int32), a)) == type(uint8);
}
```

```expect
fail: type parameter `T` is both int32 and uint8
```
