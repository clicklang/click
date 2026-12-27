# A literal in an unused declaration must fit every instance

```click
function invalid<T: uintn>(x: T) -> T { x + 256 }
```

```expect
fail: `256` is not a value of T
```
