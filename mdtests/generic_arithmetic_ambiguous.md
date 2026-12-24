# The result type cannot fix an argument calculation

```click
function identity<T>(x: T) -> T { x }

function next(x: uint32) -> uint32 { identity(x + 1) }
```

```expect
fail: ambiguous arithmetic in function `identity` argument for `T`
```
