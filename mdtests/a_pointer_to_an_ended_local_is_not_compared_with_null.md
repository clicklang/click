# A pointer to an ended local has no value to compare

The local's lifetime ends at the return, so the pointer is indeterminate
(C11 6.2.4p2). GCC compiles `return &v;` as null and returns 0 here; Clang
returns 1.

```c filename=ended_local_null.c
static int *g(void) {
    int v = 3;
    return &v;
}

int f(void) { return g() != 0; }
```

```click
verifying "ended_local_null.c";

int f() { ensures result == 1; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
