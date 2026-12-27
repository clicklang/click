# IntRange does not imply Packable

```click
function bad<T: IntRange>(x: T) -> any { pack(x) }
```

```expect
fail: Packable
```
