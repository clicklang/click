# A binding checks the type of a call in each branch

```click
function pass<T>(x: T) -> T { x }

theorem invalid(x: uint32) {
    let w: uint64 = if x == x { 0u64 } else { pass(x) + 1 };
    ensures w == 0;
}
```

```expect
fail: `pass(x)` has type `uint32`
```
