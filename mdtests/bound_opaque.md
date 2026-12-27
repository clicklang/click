# An implementation cannot be revealed at an arbitrary type

```click
bound Labeled<T> { function label(x: T) -> Integer; }
theorem bad<T: Labeled>(x: T) {
    ensures Labeled::label(x) == 0 by {
        reveal(Labeled::label(x));
        close();
    }
}
```

```expect
fail: abstract operation
```
