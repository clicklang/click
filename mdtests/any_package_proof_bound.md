# A theorem application must preserve its package bound

```click
theorem identity<T: Packable>(x: T) { ensures x == x; }

theorem missing_bound<U>(x: U) {
    ensures x == x by {
        apply(identity(x));
        close();
    }
}
```

```expect
fail: U: Packable
```
