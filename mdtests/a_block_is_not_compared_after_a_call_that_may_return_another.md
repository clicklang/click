# A block is not compared after a call that may return another

The contract of `touch` lets it free `p` and return a new block, so `p` may be
indeterminate at `*slot == p`. This `touch` returns `p`, but its callers see only
the contract.

```c filename=a_block_is_not_compared_after_a_call_that_may_return_another.c
int32* touch(int32* p, int32** slot) { *slot = p; return p; }
void idle(int32** slot) { }
int32 g(int32** slot) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    p[0] = 1;
    int32* q = touch(p, slot);
    idle(slot);
    int32 r = 0;
    if (*slot == p) { r = 7; }
    free(q);
    return r;
}
```

```click
verifying "a_block_is_not_compared_after_a_call_that_may_return_another.c";

int32* touch(int32* p, int32** slot) {
    owns *slot;
    consumes allocation(p, 4);
    consumes *p;
    produces allocation(result, 4);
    produces *result;
}

void idle(int32** slot) {
    owns *slot;
}

int32 g(int32** slot) {
    owns *slot;
    ensures result == 0 or result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
