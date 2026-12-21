# Callers must propagate the packing bound

```click
function store<T: Packable>(x: T) -> any { pack(x) }
function bad<U>(x: U) -> any { store(x) }
```

```expect
fail: U: Packable
```
