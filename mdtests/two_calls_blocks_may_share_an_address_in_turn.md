# Two calls' blocks may share an address in turn

`drop` ends the first block, so the second `make` may return the same address.
The branch is taken with an allocator that reuses blocks, and `a != b` there.

```c filename=two_calls_blocks_may_share_an_address_in_turn.c
int *make(int n);
void drop(int *p);

int reuse(void) {
    int *p = make(1);
    int a = *p;
    unsigned long x = (unsigned long)p;
    drop(p);
    int *q = make(2);
    int b = *q;
    int r = 0;
    if (x == (unsigned long)q) {
        r = a != b;
    }
    drop(q);
    return r;
}
```

```click
verifying "two_calls_blocks_may_share_an_address_in_turn.c";

extern int32* make(int32 n) {
    allocates(result, 4);
    produces result[0..1];
    ensures result != 0;
    ensures *result == n;
}

extern void drop(int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
}

int32 reuse() {
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
