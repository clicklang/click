# A literal default cannot choose an ambiguous calculation's domain

```click
function first<T>(a: T, b: T) -> T { a }

theorem missing(x: uint32) {
    ensures type_of(first(1 + 2, x + 1)) == type(Integer);
}
```

```expect
fail: ambiguous arithmetic in function `first` argument for `T`
```
