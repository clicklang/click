# A grown zeroed block is initialized once its new part is written

The first two cells hold the zeros `calloc` wrote, and the program writes the
two that `realloc` added, so the whole block may be viewed.

```c filename=grown.c
int32 last(int32 *z) { return z[3]; }
int32 top(void) {
    int32 *p; int32 *z; int32 r;
    p = calloc(2, 4);
    if (p == 0) { return 0; }
    z = realloc(p, 16);
    if (z == 0) { free(p); return 0; }
    z[2] = 1;
    z[3] = 2;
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
pass
```
