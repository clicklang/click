# An inferred signed calculation checks intermediate overflow on evaluation

```click
function first<T>(a: T, b: T) -> T { a }

theorem signed(x: int32) {
    requires x == 2147483647;
    ensures type_of(first((x + 1) - 1, x)) == type(int32);
    ensures tag(pack(first((x + 1) - 1, x))) == type(int32);
}
```

```expect
fail: `x + 1` must not overflow
```
