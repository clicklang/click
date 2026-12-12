# Indexed resource scopes restore the selection made on entry

The body can restore the captured slot or whole clause explicitly.

```c filename=with_iterated.c
void change_index(int *data, int *free_slots, int capacity, int i) { i = 1; }
int return_while_open(int *data, int *free_slots, int capacity) { return 0; }
int open_after_return(int *data, int *free_slots, int capacity) { return 0; }
```

```click
verifying "with_iterated.c";

resource slots(data: int32*, free_slots: int32*, capacity: int32) {
    field tag: int32;
    owns free_slots[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if free_slots[k] == 1 {
            owns data[k..k + 1];
        }
    }
}

void change_index(int32* data, int32* free_slots, int32 capacity, int32 i) {
    owns arena: slots(data, free_slots, capacity);
    requires i == 0 and capacity == 1 and free_slots[0] == 1;
} by {
    unfold(arena);
    with(arena[i]) { fold(arena[i]); }
    with(arena[i]) {
        step();
        have i == 1 by close();
    }
    fold(arena);
}

int32 return_while_open(int32* data, int32* free_slots, int32 capacity) {
    owns arena: slots(data, free_slots, capacity);
    requires 0 < capacity and free_slots[0] == 1;
    ensures result == 0;
} by {
    unfold(arena);
    with(arena[0]) {
        step();
    }
    fold(arena);
    close();
}

int32 open_after_return(int32* data, int32* free_slots, int32 capacity) {
    owns arena: slots(data, free_slots, capacity);
    requires 0 < capacity;
    requires forall (k: int32) { 0 <= k and k < capacity implies free_slots[k] == 1 };
    ensures result == 0;
} by {
    unfold(arena);
    step();
    with(arena[..]) {}
    with(arena[..]) { fold(arena[..]); }
    fold(arena);
    close();
}
```

```expect
pass
```
