# A slot an `allocates` callee wrote is compared with the block it returns

`mk`'s contract does not say what it stored in `*slot`, so `g` may return either
value.

```c filename=a_slot_an_allocates_callee_wrote_is_compared_with_its_result.c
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
verifying "a_slot_an_allocates_callee_wrote_is_compared_with_its_result.c";

extern int32* fresh_int() {
    allocates(result, 4);
    produces *result;
    ensures result != 0;
}

int32* mk(int32** slot) {
    owns *slot;
    allocates(result, 4);
    produces *result;
    ensures *slot == result;
}

int32 g(int32** slot) {
    owns *slot;
    ensures result == 0 or result == 7;
}
```

```expect
pass
```
