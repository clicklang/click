# A numeral checked after inference must fit even in a static query

```click
function first<T>(a: T, b: T) -> T { a }

theorem oversized(x: uint8) {
    ensures type_of(first(256, x)) == type(uint8);
}
```

```expect
fail: `256` is not a value of uint8
```
