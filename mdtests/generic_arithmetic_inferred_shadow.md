# Even an unselected match arm checks operands in its own scope

```click
function first<T>(a: T, b: T) -> T { a }

theorem wrong_width(a: uint8) {
    ensures type_of(first(match Option<uint32>::None {
        Option::None => 0,
        Option::Some(a) => a + 1,
    }, a)) == type(uint8);
}
```

```expect
fail: `uint8` arithmetic needs `uint8` operands, but `a` has type `uint32`
```
