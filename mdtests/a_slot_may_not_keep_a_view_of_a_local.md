# A slot may not keep a view of a local

`local` is dead when `put` returns, so the slot it gives back would view memory
that no longer exists.

```c filename=a_slot_may_not_keep_a_view_of_a_local.c
int put(int **z) {
    int local = 7;
    *z = &local;
    return 0;
}
```

```click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "a_slot_may_not_keep_a_view_of_a_local.c";

int32 put(int32** z) {
    owns slot(z);
} by {
    step();
    step();
    unfold(slot(z));
    step();
    fold(slot(z));
    step();
    close();
}
```

```expect
fail: body views memory no borrow holds
```
