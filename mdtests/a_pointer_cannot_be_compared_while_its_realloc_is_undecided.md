# A pointer cannot be compared while its realloc is undecided

If `realloc` moved the block, `malloc` can reuse the old address for `m`, so `f`
can return 1. `p` then points into an ended block, and comparing it is undefined.

```c filename=a_pointer_cannot_be_compared_while_its_realloc_is_undecided.c
int32 f() {
    int32* p = malloc(8);
    if (p == 0) { return 0; }
    int32* next = malloc(8);
    if (next == 0) { free(p); return 0; }
    int32* q = realloc(p, 4096);
    int32* m = malloc(8);
    if (m == 0) {
        free(next);
        if (q == 0) { free(p); return 0; }
        free(q);
        return 0;
    }
    int32 r = 0;
    if (m == p) { r = 1; }
    free(m);
    free(next);
    if (q == 0) { free(p); return 0; }
    free(q);
    return r;
}
```

```click
verifying "a_pointer_cannot_be_compared_while_its_realloc_is_undecided.c";

int32 f() {
    ensures result == 0;
}
```

```expect
fail: use of a pointer into a block that `realloc` may have freed
```
