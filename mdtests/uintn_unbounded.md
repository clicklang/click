# An unbounded parameter cannot name a wrapping context

```click
function invalid<T: Packable>(x: T) -> T { (x + 1 : T) }
```

```expect
fail: T: uintn
```
