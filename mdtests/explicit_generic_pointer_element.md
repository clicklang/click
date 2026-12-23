# An arbitrary type parameter need not have a C representation

```click
function kind<T>() -> type { type(T) }

theorem arbitrary<T>() {
    ensures kind<T*>() == kind<T*>();
}
```

```expect
fail: pointer element type `T` must have a C representation
```
