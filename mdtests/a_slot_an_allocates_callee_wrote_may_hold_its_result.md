# A slot an `allocates` callee wrote may hold the block it returns

`mk` stores the new block in `*slot` before returning it, so `*slot == q` holds
after the call and `g` returns 7. The read of `*slot` does not predate the block.

```c filename=a_slot_an_allocates_callee_wrote_may_hold_its_result.c
int32* fresh_int(void);
int32* mk(int32** slot) { int32* q = fresh_int(); *slot = q; return q; }
int32 g(int32** slot) {
    int32* q = mk(slot);
    int32 r = 0;
    if (*slot == q) { r = 7; }
    free(q);
    return r;
}
```

```click
verifying "a_slot_an_allocates_callee_wrote_may_hold_its_result.c";

extern int32* fresh_int() {
    allocates(result, 4);
    produces *result;
    ensures result != 0;
}

int32* mk(int32** slot) {
    owns *slot;
    allocates(result, 4);
    produces *result;
}

int32 g(int32** slot) {
    owns *slot;
    ensures result == 0;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
