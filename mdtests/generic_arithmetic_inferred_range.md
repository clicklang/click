# A literal in a deferred sum must fit the selected format

```click
function first<T>(a: T, b: T) -> T { a }

theorem range(a: uint8) {
    ensures type_of(first(256 - 1, a)) == type(uint8);
}
```

```expect
fail: `256` is not a value of uint8
```
