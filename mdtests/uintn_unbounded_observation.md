# An unused definition needs the bound to observe a parameter

```click
function invalid<T: Packable>(x: T) -> Integer { to_integer(x) }
```

```expect
fail: Integer context cannot observe an operand of type parameter `T`
```
