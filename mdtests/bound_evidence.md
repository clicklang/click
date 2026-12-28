# A type equality cannot supply a missing bound

```click
bound Labeled<T> {}
instance Labeled<uint32> {}
theorem labeled<T: Labeled>(x: T) { ensures x == x; }

theorem unbounded<U>(x: U) {
    requires type(U) == type(uint32);
    ensures x == x by {
        apply(labeled(x));
        close();
    }
}
```

```expect
fail: U: Labeled
```
