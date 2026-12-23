# A call refuses the unwritten tail of a grown `calloc` block

The range starts in the zeros `realloc` kept and ends in bytes nothing wrote, so
`g` cannot view all of it as initialized memory.

```c filename=a_call_refuses_the_unwritten_tail_of_a_grown_calloc_block.c
int32 g(int32* z) { return z[5]; }
int32 f() {
    int32* p = calloc(4, 4);
    if (p == 0) { return 0; }
    int32* q = realloc(p, 32);
    if (q == 0) { free(p); return 0; }
    int32 r = g(q);
    free(q);
    return r;
}
```

```click
verifying "a_call_refuses_the_unwritten_tail_of_a_grown_calloc_block.c";

int32 g(int32* z) {
    views z[0..8];
    ensures result == z[5];
}

int32 f() {
    ensures true;
}
```

```expect
fail: the caller has not initialized every byte of it
```
