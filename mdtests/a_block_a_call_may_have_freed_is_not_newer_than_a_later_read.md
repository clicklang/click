# A block a call may have freed is not newer than a later read

`touch` stores `p` in `*slot` and returns `p`, without saying the allocation it
returns is `p`'s. After `idle` gives `*slot` back, the slot still holds `p`, so `g`
returns 7. Forgetting the block's claim at `touch` must not make the read look
older than the block.

```c filename=a_block_a_call_may_have_freed_is_not_newer_than_a_later_read.c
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
verifying "a_block_a_call_may_have_freed_is_not_newer_than_a_later_read.c";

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
    ensures result == 0;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
