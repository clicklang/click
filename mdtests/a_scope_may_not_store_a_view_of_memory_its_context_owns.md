# A scope may not store a view of memory its context owns

Closing `with` folds `slot(z)` again. The store inside it made the slot view
`*y`, which `run` owns and then frees.

```c filename=a_scope_may_not_store_a_view_of_memory_its_context_owns.c
#include <stdlib.h>

int run(int **z, int *y) {
    *z = y;
    free(y);
    return **z;
}
```

```click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "a_scope_may_not_store_a_view_of_memory_its_context_owns.c";

int32 run(int32** z, int32* y) {
    owns slot(z);
    consumes *y;
    consumes allocation(y, 4);
} by {
    with(slot(z)) {
        step();
    }
    step();
    unfold(slot(z));
    step();
    fold(slot(z));
    close();
}
```

```expect
fail: closing `with(slot(z))` body views memory no borrow holds
```
