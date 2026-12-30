# A later read is compared with a block a call returned

The contracts say that `touch` returns `p` and stores it, and that `idle` leaves
`*slot` alone, so `p` is still live at the comparison.

```c filename=a_later_read_is_compared_with_a_block_a_call_may_have_freed.c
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
verifying "a_later_read_is_compared_with_a_block_a_call_may_have_freed.c";

int32* touch(int32* p, int32** slot) {
    owns *slot;
    consumes allocation(p, 4);
    consumes *p;
    produces allocation(result, 4);
    produces *result;
    ensures result == p;
    ensures *slot == p;
}

void idle(int32** slot) {
    owns *slot;
    ensures *slot == old(*slot);
}

int32 g(int32** slot) {
    owns *slot;
    ensures result == 0 or result == 7;
}
```

```expect
pass
```
