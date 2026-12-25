# A generic signed operation needs an overflow policy

```click
function add<T: intn>(x: T, y: T) -> T { (x + y : T) }
```

```expect
fail: needs a named operation
```
