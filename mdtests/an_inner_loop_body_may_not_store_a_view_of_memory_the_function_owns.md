# An inner loop body may not store a view of memory the function owns

The outer loop's body holds only a view of `*y`, so the inner loop has no owner
of it in reach. `run` still owns `*y` outside both loops and frees it.

```c filename=an_inner_loop_body_may_not_store_a_view_of_memory_the_function_owns.c
#include <stdlib.h>

int run(int **z, int *y) {
    int i = 0;
    while (i < 1) {
        int j = 0;
        while (j < 1) {
            *z = y;
            j = j + 1;
        }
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

verifying "an_inner_loop_body_may_not_store_a_view_of_memory_the_function_owns.c";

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
            step();
            step();
            loop {
                owns slot(z);
                invariant 0 <= j and j <= 1;
                decreases 1 - j;
                maintain by {
                    unfold(slot(z));
                    step();
                    fold(slot(z));
                    step();
                    close();
                }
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
