# A literal must fit the selected instance even in a static query

```click
function identity<T>(x: T) -> T { x }
theorem bad() { ensures type_of(identity<uint8>(256)) == type(uint8); }
```

```expect
fail: `256` is not a value of uint8
```
