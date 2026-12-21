# An empty list still needs a packable element type

```click
function bad<T>(x: T) -> any { pack(List<T>::Nil) }
```

```expect
fail: T: Packable
```
