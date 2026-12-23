# A loop body may not store a view from under a folded owner

`run` owns `*y` two resources deep in `outer(y)`, which the loop views. The
body opens both and stores `y` in `slot(z)`. No borrow backs that view, so it is
refused without looking for the owner.

```c filename=a_loop_body_may_not_store_a_view_from_under_a_folded_owner.c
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

resource inner(y: int32*) {
    owns *y;
}

resource outer(y: int32*) {
    owns inner(y);
}

verifying "a_loop_body_may_not_store_a_view_from_under_a_folded_owner.c";

int32 run(int32** z, int32* y) {
    owns slot(z);
    consumes outer(y);
    consumes allocation(y, 4);
} by {
    step();
    step();
    loop {
        owns slot(z);
        views outer(y);
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
        maintain by {
            unfold(slot(z));
            step();
            unfold(outer(y));
            unfold(inner(y));
            fold(slot(z));
            step();
            close();
        }
    }
    unfold(outer(y));
    unfold(inner(y));
    step();
    unfold(slot(z));
    step();
    fold(slot(z));
    close();
}
```

```expect
fail: body views memory this loop only reads
```
