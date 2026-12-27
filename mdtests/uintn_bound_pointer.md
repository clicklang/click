# An unsigned pointee does not make its pointer unsigned

```click
function identity<T: uintn>(x: T) -> T { x }

theorem invalid(x: uint32*) {
    ensures identity(x) == x;
}
```

```expect
fail: does not satisfy `uintn`
```
