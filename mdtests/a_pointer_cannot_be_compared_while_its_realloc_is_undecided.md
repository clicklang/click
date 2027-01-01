# A pointer is not compared with a new block while its realloc is undecided

If `realloc` moved the block, `malloc` can reuse the old address for `m`, so `f`
can return 1. GCC and Clang do not agree on the answer, so the comparison is refused.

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
fail: comparison of two pointers that are not both shown to point to live objects
```
