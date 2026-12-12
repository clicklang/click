# Deduction without premises

`close()` can use the precondition below. Calling `deduce()` with zero
arguments requires a proof independent of that precondition.

```click
theorem empty_using_uses_nothing(x: int32) {
    requires 0 <= x;
    ensures 0 <= x by {
        deduce();
    }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
