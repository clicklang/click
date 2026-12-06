# Iterated ownership can be rearranged after return

The indexed proof opens and restores a slot selected by the returned index.
The whole-clause proof uses the returned byte pointer to group a surviving
range into the resource required by the contract. Both use ordinary proof steps on the returned state.

```c filename=iterated_ownership_after_return.c
int pick_slot(unsigned char *data, int *free_slots, int capacity) {
    return 0;
}

unsigned char *package(unsigned char *data, int *free_slots, int capacity) {
    return data;
}
```

```click
resource arena_slots(data: uint8*, free_slots: int32*, capacity: int32) {
    owns free_slots[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if free_slots[k] == 1 {
            owns data[k..k + 1];
        }
    }
}

verifying "iterated_ownership_after_return.c";

int32 pick_slot(uint8* data, int32* free_slots, int32 capacity) {
    requires 0 < capacity;
    owns arena_slots(data, free_slots, capacity);
    requires free_slots[0] == 1;
    ensures result == 0;
} by {
    mark args;
    step();
    unfold(arena_slots(data, free_slots, capacity));
    unfold(at(args, arena_slots(data, free_slots, capacity))[result]);
    fold(arena_slots(data, free_slots, capacity)[result]);
    fold(arena_slots(data, free_slots, capacity));
    close();
}

uint8* package(uint8* data, int32* free_slots, int32 capacity) {
    requires 0 < capacity;
    consumes free_slots[0..capacity];
    consumes data[0..capacity];
    requires forall (k: int32) { 0 <= k and k < capacity implies free_slots[k] == 1 };
    produces arena_slots(result, free_slots, capacity);
    ensures result == data;
} by {
    mark args;
    step();
    fold(arena_slots(result, free_slots, capacity)[..]);
    unfold(at(args, arena_slots(data, free_slots, capacity))[..]);
    fold(arena_slots(result, free_slots, capacity)[..]);
    fold(arena_slots(result, free_slots, capacity));
    close();
}
```

```expect
pass
```
