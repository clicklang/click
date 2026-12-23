# A true comparison of wide literals does not refute a path

The requirement holds of the Integers it states. Read as a C comparison it
converted `-128` to 2^64 - 128, was false, and proved every goal. The true
counterpart is `a_comparison_of_wide_literals_is_exact.md`.

```click
theorem satisfiable_requirement_proves_false() {
    requires 18428729675200069632 > (0 - 128);
    ensures false by { close(); }
}
```

```expect
fail: `close()` failed
```
