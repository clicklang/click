# A user bound alone supplies no permission to pack

```click
bound Labeled<T> {}
function store<T: Labeled>(x: T) -> any { pack(x) }
```

```expect
fail: T: Packable
```
