# An `abs` of a one-field struct is refused

A struct of one `int` is passed as that `int`, so Clang takes this function for
the C library's `abs` too, and at -O1 a call from another file returns 3 for a
box of -3 and not 7.

```c filename=an_abs_of_a_struct_is_refused.c
struct box { int v; };

int abs(struct box b) {
    return 7;
}
```

```click
verifying "an_abs_of_a_struct_is_refused.c";

int32 abs(struct box b) {
    ensures result == 7;
}
```

```expect
fail: definition of `abs` with external linkage is not supported
```
