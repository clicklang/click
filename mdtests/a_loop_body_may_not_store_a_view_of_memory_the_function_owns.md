# A loop body may not store a view of memory the function owns

The loop declares `views *y`, so its body cannot see that `run` still owns
`*y`. The body stores `y` in `slot(z)`, and after the loop `run` frees `y`
while `slot(z)` still views it. The last read is a use after free.

```c filename=a_loop_body_may_not_store_a_view_of_memory_the_function_owns.c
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

verifying "a_loop_body_may_not_store_a_view_of_memory_the_function_owns.c";

int32 run(int32** z, int32* y) {
    owns slot(z);
    consumes *y;
    consumes allocation(y, 4);
} by {
    step();
    step();
    loop {
        owns slot(z);
        views *y;
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
        maintain by {
            unfold(slot(z));
            step();
            fold(slot(z));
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
