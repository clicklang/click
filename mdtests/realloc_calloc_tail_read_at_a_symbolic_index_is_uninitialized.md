# A symbolic index past a grown `calloc` block's zeros reads unwritten storage

`realloc` keeps the sixteen zeroed bytes and leaves the rest of the new block
unwritten. The index is at least four, so `q[i]` reads a byte nothing wrote.

```c filename=realloc_calloc_tail_read_at_a_symbolic_index_is_uninitialized.c
int32 f(int32 i) {
    int32* p = calloc(4, 4);
    if (p == 0) { return 0; }
    int32* q = realloc(p, 32);
    if (q == 0) { free(p); return 0; }
    int32 r = q[i];
    free(q);
    return r;
}
```

```click
verifying "realloc_calloc_tail_read_at_a_symbolic_index_is_uninitialized.c";

int32 f(int32 i) {
    requires 4 <= i and i < 8;
    ensures true;
}
```

```expect
fail: undefined behavior: read of uninitialized storage
```
