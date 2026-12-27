# Predicates enforce the same bound at a static application

```click
predicate equal<T: uintn>(a: T, b: T) { a == b }

theorem invalid(x: Bool) {
    ensures equal<Bool>(x, x);
}
```

```expect
fail: does not satisfy `uintn`
```
