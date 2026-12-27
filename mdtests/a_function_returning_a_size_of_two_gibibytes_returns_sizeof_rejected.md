# A returned size of 2 GiB or more is not different from `sizeof`

The contract's `sizeof` is the number the C computes, at any size.

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
unsigned long f(void) { return sizeof(struct b); }
```

```click
verifying "run.c";

uint64 f() {
    ensures result != sizeof(struct b);
}
```

```expect
fail: unclosed goal
```
