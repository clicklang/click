# Growing a zeroed block leaves the new part unwritten

`calloc` zeroes eight bytes and `realloc` adds eight unwritten ones. A callee
that views the whole block as initialized may not be handed it.

```c filename=grown.c
int32 last(int32 *z) { return z[3]; }
int32 top(void) {
    int32 *p; int32 *z; int32 r;
    p = calloc(2, 4);
    if (p == 0) { return 0; }
    z = realloc(p, 16);
    if (z == 0) { free(p); return 0; }
    r = last(z);
    free(z);
    return r;
}
```

```click
verifying "grown.c";

int32 last(int32* z) {
    views z[0..4];
    ensures result == z[3];
}
int32 top() {
    ensures result == result;
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
