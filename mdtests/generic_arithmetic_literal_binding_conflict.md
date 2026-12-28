# A later call cannot specialize the value bound by an untyped let

```click
function first<T>(a: T, b: T) -> T { a }

theorem fixed(a: uint8) {
    let one = 1;
    ensures type_of(first(a, one)) == type(uint8);
}
```

```expect
fail: type parameter `T` is both uint8 and Integer
```
