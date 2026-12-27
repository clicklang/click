# A parameter without ownership may equal a call's new block

Nothing says `old` points to a live object. It may be a pointer the caller kept
after a `free`, and `make` may return that address.

```c filename=a_parameter_without_ownership_may_equal_a_calls_new_block.c
int *make(int n);
void drop(int *p);

int same(int *old) {
    int *q = make(2);
    int r = 0;
    if (old == q) {
        r = 1;
    }
    drop(q);
    return r;
}
```

```click
verifying "a_parameter_without_ownership_may_equal_a_calls_new_block.c";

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

int32 same(int32* old) {
    ensures result == 0;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
