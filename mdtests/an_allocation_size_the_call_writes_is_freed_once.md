# An allocation whose size the call writes is freed once

`make` stores the size of its new block in `*n`. The block's lifetime ends at
the first `free`.

```c filename=an_allocation_size_the_call_writes_is_freed_once.c
void free(void *p);
uint8 *make(int32 *n);

int32 freed_twice() {
    int32 n = 4;
    uint8 *p = make(&n);
    free(p);
    free(p);
    return n;
}
```

```click
verifying "an_allocation_size_the_call_writes_is_freed_once.c";

extern uint8 *make(int32 *n) {
    owns n[0..1];
    ensures n[0] == 8;
    ensures result != 0;
    allocates(result, n[0]);
    produces uninitialized(result[0..n[0]]);
}

int32 freed_twice() {
    ensures result == 8;
}
```

```expect
fail: cannot free an allocation whose lifetime has already ended
```
