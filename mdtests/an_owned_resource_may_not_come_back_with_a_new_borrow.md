# An owned resource may not come back with a new borrow

`put` returns the `slot(z)` it was given, but it now reads `*y`, which `run`
lent for the call and then frees. `get` would read freed memory.

```c filename=an_owned_resource_may_not_come_back_with_a_new_borrow.c
#include <stdlib.h>

struct slot { int *q; };

void put(struct slot *z, int *q) {
    z->q = q;
}

int get(struct slot *z) {
    return *z->q;
}

int run(struct slot *z, int *y) {
    *y = 42;
    put(z, y);
    free(y);
    return get(z);
}
```

```click
resource reader(q: int32*) {
    views *q;
}

resource slot(z: struct slot*) {
    owns z->q;
    owns reader(z->q);
}

verifying "an_owned_resource_may_not_come_back_with_a_new_borrow.c";

void put(struct slot* z, int32* q) {
    owns slot(z);
    views *q;
} by {
    unfold(slot(z));
    step();
    step();
    fold(reader(q));
    fold(slot(z));
    close();
}

int32 get(struct slot* z) {
    owns slot(z);
} by {
    unfold(slot(z));
    unfold(reader(z->q));
    step();
    fold(reader(z->q));
    fold(slot(z));
    close();
}

int32 run(struct slot* z, int32* y) {
    owns slot(z);
    consumes *y;
    consumes allocation(y, 4);
} by {
    step();
    step();
    step();
    step();
    step();
    close();
}
```

```expect
fail: a resource inside it has a `views`
```
