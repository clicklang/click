# Renaming an introduced binder preserves a free reference

The right side of the original goal reads the parameter. It cannot be
proved merely because the introduced variable has the same name.

```click
theorem cannot_capture(n: int32) {
    ensures forall (k: int32) { k == n } by {
        intro(n) {
            have n == n by close();
            close();
        }
    }
}
```

```expect
fail: could not
```
