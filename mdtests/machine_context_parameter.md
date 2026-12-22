# A type parameter does not supply an integer domain

```click
function invalid<T>(x: T) -> Integer { (x : Integer) }
```

```expect
fail: Integer context cannot observe an operand of type parameter `T`
```
