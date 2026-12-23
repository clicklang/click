# A call views the kept zeros and the written tail of a grown `calloc` block

The first sixteen bytes are zeros `realloc` kept and `f` writes the other
sixteen, so all of the range is initialized.

```c filename=a_call_views_the_kept_zeros_and_the_written_tail_of_a_calloc_block.c
int32 g(int32* z) { return z[5]; }
int32 f() {
    int32* p = calloc(4, 4);
    if (p == 0) { return 0; }
    int32* q = realloc(p, 32);
    if (q == 0) { free(p); return 0; }
    q[4] = 1;
    q[5] = 1;
    q[6] = 1;
    q[7] = 1;
    int32 r = g(q);
    free(q);
    return r;
}
```

```click
verifying "a_call_views_the_kept_zeros_and_the_written_tail_of_a_calloc_block.c";

int32 g(int32* z) {
    views z[0..8];
    ensures result == z[5];
}

int32 f() {
    ensures true;
}
```

```expect
pass
```
