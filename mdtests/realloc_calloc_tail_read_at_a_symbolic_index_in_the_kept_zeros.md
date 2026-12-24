# A symbolic index within the zeros a grown `calloc` block keeps is defined

The facts bound `i` inside the sixteen bytes `realloc` copied from the zeroed
block, so `q[i]` reads initialized storage. In `g` the function writes the whole
tail before it reads there.

```c filename=realloc_calloc_tail_read_at_a_symbolic_index_in_the_kept_zeros.c
int32 f(int32 i) {
    int32* p = calloc(4, 4);
    if (p == 0) { return 0; }
    int32* q = realloc(p, 32);
    if (q == 0) { free(p); return 0; }
    int32 r = q[i];
    free(q);
    return r;
}
int32 g(int32 i) {
    int32* p = calloc(4, 4);
    if (p == 0) { return 0; }
    int32* q = realloc(p, 32);
    if (q == 0) { free(p); return 0; }
    q[4] = 1;
    q[5] = 1;
    q[6] = 1;
    q[7] = 1;
    int32 r = q[i];
    free(q);
    return r;
}
```

```click
verifying "realloc_calloc_tail_read_at_a_symbolic_index_in_the_kept_zeros.c";

int32 f(int32 i) {
    requires 0 <= i and i < 4;
    ensures true;
}

int32 g(int32 i) {
    requires 4 <= i and i < 8;
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
