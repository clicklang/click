# Different callbacks of the same type may disagree

```click
theorem bogus(f: fn(Integer) -> Integer, g: fn(Integer) -> Integer, x: Integer) {
    ensures f(x) == g(x);
}
```

```expect
fail: could not establish
```
