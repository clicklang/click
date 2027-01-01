# Blocks whose size may become zero may share an address

The size is read after the call. What the contract requires of `n[0]` at the
call, and what it ensures only under a condition, do not make it nonzero.

```c filename=blocks_of_a_size_that_may_become_zero_may_share_an_address.c
void free(void *p);
uint8 *make(int32 *n);

int32 f() {
    int32 n = 4;
    uint8 *p = make(&n);
    n = 4;
    uint8 *q = make(&n);
    int32 different = p != q;
    free(q);
    free(p);
    return different;
}
```

```click
verifying "blocks_of_a_size_that_may_become_zero_may_share_an_address.c";

extern uint8 *make(int32 *n) {
    owns n[0..1];
    requires n[0] == 4;
    ensures 0 <= n[0] and n[0] < 9;
    ensures old(n[0]) == 5 implies n[0] == 8;
    ensures result != 0;
    allocates(result, n[0]);
    produces uninitialized(result[0..n[0]]);
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
