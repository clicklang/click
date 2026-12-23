# Indexed unfold and fold select a guarded ownership slot

The resource's clause supplies the two-cell range for the index. The proof
uses the name of the open instance even after C changes its pointer argument.
The slot index is evaluated after C changes it from one to zero. The second
proof selects an open child’s whole clause after return.

```c filename=indexed_iterated_ownership.c
void update_slot(int *data, int *free_slots, int capacity, int i) {
    i = 0;
    data = 0;
}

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

resource wrapper(data: int32*, free_slots: int32*, capacity: int32) {
    owns arena: arena_slots(data, free_slots, capacity);
}

verifying "indexed_iterated_ownership.c";

void update_slot(int32* data, int32* free_slots, int32 capacity, int32 i) {
    requires i == 1;
    requires 0 < capacity;
    owns arena: arena_slots(data, free_slots, capacity);
    requires free_slots[0] == 1;
} by {
    let { tag: retained_tag } = unfold(arena);
    step();
    unfold(arena[i]);
    step();
    fold(arena[i]);
    let arena = fold(arena_slots(old(data), free_slots, capacity), { tag: retained_tag });
}

int32 whole_after_return(int32* data, int32* free_slots, int32 capacity) {
    requires 0 < capacity;
    requires capacity <= 536870911;
    owns r: wrapper(data, free_slots, capacity);
    requires forall (k: int32) { 0 <= k and k < capacity implies free_slots[k] == 1 };
    ensures result == 0;
} by {
    unfold(r);
    unfold(r.arena);
    step_until(function.exit);
    unfold(r.arena[..]);
    fold(r.arena[..]);
    fold(r.arena);
    fold(r);
    close();
}
```

```expect
pass
```
