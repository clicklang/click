# A loop body may not store a view the loop does not declare

The loop does not mention `*y`, but its body can still read what `run` owns.
Storing that view in `slot(z)` leaves it dangling once `run` frees `y`.

```c filename=a_loop_body_may_not_store_a_view_the_loop_does_not_declare.c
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

verifying "a_loop_body_may_not_store_a_view_the_loop_does_not_declare.c";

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
