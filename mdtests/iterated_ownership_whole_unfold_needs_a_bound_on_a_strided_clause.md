# A strided clause needs its own bound to unfold whole

This is `whole_after_return` from `indexed_iterated_ownership.md` without its
bound on `capacity`. Each element is two cells, so the clause becomes
`data[0..2 * capacity]`. The guards bound only `capacity`, so with 1,000,000,000
slots that range is longer than one range of `int32` cells may be.

```c filename=strided.c
int whole_after_return(int *data, int *free_slots, int capacity) {
    return 0;
}
```

```click
resource arena_slots(data: int32*, free_slots: int32*, capacity: int32) {
    field tag: int32;
    owns free_slots[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if free_slots[k] == 1 {
            owns data[2 * k..2 * k + 2];
        }
    }
}

verifying "strided.c";

int32 whole_after_return(int32* data, int32* free_slots, int32 capacity) {
    requires 0 < capacity;
    owns arena: arena_slots(data, free_slots, capacity);
    requires forall (k: int32) { 0 <= k and k < capacity implies free_slots[k] == 1 };
    ensures result == 0;
} by {
    unfold(arena);
    step_until(function.exit);
    unfold(arena[..]);
    fold(arena[..]);
    fold(arena);
    close();
}
```

```expect
fail: the unfolded cells may not fit in one `int32` range
```
