# A scope in a loop may not store a view of memory the function owns

Closing `with` folds `slot(z)` again. The store inside it made the slot view
`*y`, which `run` owns and then frees.

```c filename=a_scope_in_a_loop_may_not_store_a_view_of_memory_the_function_owns.c
#include <stdlib.h>

int run(int **z, int *y) {
    int i = 0;
    while (i < 1) {
        *z = y;
        i = i + 1;
    }
    free(y);
    return **z;
}
```

```click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "a_scope_in_a_loop_may_not_store_a_view_of_memory_the_function_owns.c";

int32 run(int32** z, int32* y) {
    owns slot(z);
    consumes *y;
    consumes allocation(y, 4);
} by {
    step();
    step();
    loop {
        owns slot(z);
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
        maintain by {
            with(slot(z)) {
                step();
            }
            step();
            close();
        }
    }
    step();
    unfold(slot(z));
    step();
    fold(slot(z));
    close();
}
```

```expect
fail: body views memory the function owns outside this loop
```
