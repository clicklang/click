# A type value equality cannot authorize a generic theorem application

```click
theorem plain<T: uintn>(x: T) { ensures x == x; }

theorem unbounded<U>(x: U) {
    requires type(U) == type(uint32);
    ensures x == x by {
        apply(plain(x));
        close();
    }
}
```

```expect
fail: U: uintn
```
