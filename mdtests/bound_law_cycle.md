# The proof of a law cannot use a generic theorem requiring its own instance

```click
bound Impossible<T> {
    law absurd() { ensures 0 == 1; }
}
theorem helper<T: Impossible>() {
    ensures 0 == 1 by {
        apply(Impossible::absurd<T>());
        close();
    }
}
theorem circular() {
    ensures 0 == 1 by {
        apply(helper<int32>());
        close();
    }
}
instance Impossible<int32> { law absurd = circular; }
```

```expect
fail: unavailable until its laws are proved
```
