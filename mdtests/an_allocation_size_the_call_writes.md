# An allocation size the call writes

`make` stores the size of its new block in `*n`, and its contract states that
size. The caller frees the block, also after it changes `n`, and two calls make
two blocks.

```c filename=an_allocation_size_the_call_writes.c
void free(void *p);
uint8 *make(int32 *n);

int32 make_and_free() {
    int32 n = 4;
    uint8 *p = make(&n);
    n = n + 1;
    free(p);
    return n;
}

int32 make_twice() {
    int32 n = 4;
    uint8 *p = make(&n);
    uint8 *q = make(&n);
    int32 different = p != q;
    free(q);
    free(p);
    return different;
}
```

```click
verifying "an_allocation_size_the_call_writes.c";

extern uint8 *make(int32 *n) {
    owns n[0..1];
    ensures n[0] == 8;
    ensures result != 0;
    allocates(result, n[0]);
    produces uninitialized(result[0..n[0]]);
}

int32 make_and_free() {
    ensures result == 9;
}

int32 make_twice() {
    ensures result == 1;
}
```

```expect
pass
```
