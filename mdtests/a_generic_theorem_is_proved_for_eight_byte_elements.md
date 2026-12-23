# A generic theorem is proved for 8-byte elements

A theorem over `T*` is proved once, with `p + 1` eight bytes past `p`. What
`step` states depends on that size, so it does not apply to an `int32*`, whose
elements are 4 bytes: `end - start` is 4 in the compiled `gap`.
`mdtests/a_generic_theorem_about_any_element_size.md` has the uses that hold.

```c filename=gap.c
unsigned long gap(int *p) {
    return (unsigned long)(p + 1) - (unsigned long)p;
}
```

```click
verifying "gap.c";

theorem step<T>(p: T*) {
    ensures address(p + 1) == address(p) + 8u64 by { close(); }
}

uint64 gap(int32* p) {
    ensures result == 8u64 by {
        apply(step(p));
        close();
    }
}
```

```expect
fail: theorem `step` was proved for elements of 8 bytes and what it states can depend on that size, but `int32` has 4
```
