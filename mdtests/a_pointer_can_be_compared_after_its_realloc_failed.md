# A pointer can be compared after its realloc failed

The true control for `a_pointer_cannot_be_compared_while_its_realloc_is_undecided.md`.
Copying `p` early is not a use of its value, and a null result leaves its block alive.

```c filename=a_pointer_can_be_compared_after_its_realloc_failed.c
int32 f() {
    int32* p = malloc(8);
    if (p == 0) { return 0; }
    p[1] = 0;
    int32* q = realloc(p, 4096);
    int32* copy = p;
    if (q == 0) {
        int32 r = copy != p;
        int32* second = p + 1;
        r = r + *second;
        free(p);
        return r;
    }
    free(q);
    return 0;
}
```

```click
verifying "a_pointer_can_be_compared_after_its_realloc_failed.c";

int32 f() {
    ensures result == 0;
}
```

```expect
pass
```
