# Two opened slots may exchange their pointers

Each `views` came out of a slot the function owns, so each may be folded into
the other slot. The second function folds at its exit, after `return` ended its
local.

```c filename=two_opened_slots_may_exchange_their_pointers.c
void swap(int **a, int **b) {
    int *t = *a;
    *a = *b;
    *b = t;
}

int read(int **z) {
    int unused = 0;
    return **z;
}
```

```click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "two_opened_slots_may_exchange_their_pointers.c";

void swap(int32** a, int32** b) {
    owns slot(a);
    owns slot(b);
    ensures *a == old(*b);
    ensures *b == old(*a);
} by {
    unfold(slot(a));
    unfold(slot(b));
    step();
    step();
    step();
    step();
    fold(slot(a));
    fold(slot(b));
    step_until(function.exit);
    close();
}

int32 read(int32** z) {
    owns slot(z);
} by {
    step();
    step();
    unfold(slot(z));
    step();
    fold(slot(z));
    close();
}
```

```expect
pass
```
