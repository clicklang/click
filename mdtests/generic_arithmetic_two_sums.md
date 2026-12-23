# Two calculations cannot supply each other with a type

```click
function first<T>(a: T, b: T) -> T { a }

theorem conflict(x: uint32) {
    ensures type_of(first(x + 1, x + 2)) == type(uint32);
}
```

```expect
fail: ambiguous arithmetic in function `first` argument for `T`
```
