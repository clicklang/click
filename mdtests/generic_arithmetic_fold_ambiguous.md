# A fold's return type cannot choose a generic argument

```click
function first<T>(x: T, y: T) -> T { x }

function unbounded(lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |a, k| { first(k + 1, k + 2) })
}

theorem query(n: int32) {
    ensures type_of(unbounded(n, n)) == type(Integer);
}
```

```expect
fail: ambiguous arithmetic in function `first` argument for `T`
```
