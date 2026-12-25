# A reveal needs its own evidence for the calculation

```click
function identity<T>(x: T) -> T { x }

theorem ambiguous(x: uint32) {
    ensures identity<uint32>(x + 1) == (x + 1 : uint32) by {
        reveal(identity(x + 1));
        close();
    }
}
```

```expect
fail: ambiguous arithmetic in function `identity` argument for `T`
```
