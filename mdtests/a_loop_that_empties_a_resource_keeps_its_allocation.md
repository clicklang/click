# A loop that empties a resource keeps its allocation

Storing 0 to `b->full` takes the block out of `buf(b)` without freeing it. The
loop still holds the block, so it does not return to its head with `buf(b)`
alone, and the leak is not hidden.

```c filename=a_loop_that_empties_a_resource_keeps_its_allocation.c
#include <stdlib.h>
struct buf { int *p; int full; };
void f(struct buf *b) {
    int k = 0;
    while (k < 2) {
        b->full = 0;
        k = k + 1;
    }
}
```

```click
verifying "a_loop_that_empties_a_resource_keeps_its_allocation.c";
resource cellbox(p: int32*, full: int32) {
    if full != 0 { owns allocation(p, 4); owns p[0..1]; }
}
resource buf(b: struct buf*) { owns b->p; owns b->full; owns cellbox(b->p, b->full); }
void f(struct buf* b) { owns buf(b); } by {
    step(); step();
    loop {
        owns buf(b);
        invariant 0 <= k;
        invariant k <= 2;
        decreases 2 - k;
        maintain by {
            unfold(buf(b));
            step();
            fold(cellbox(b->p, 0));
            fold(buf(b));
            step();
            close();
        }
    }
    step();
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
