# a free inside an opened resource is not settled by it

An open `two(b)` stays listed beside its exposed body. The block `free(b)`
takes is a piece of that body, so `two(b)` does not show that the memory it
covers misses the block. The scope cannot close without the piece.

```c filename=a_free_inside_an_opened_resource_is_not_settled_by_it.c
#include <stdlib.h>
void f(int *b) { free(b); }
```

```click
verifying "a_free_inside_an_opened_resource_is_not_settled_by_it.c";

resource two(p: int32*) { owns p[0..2]; }

void f(int32* b) {
    consumes allocation(b, 4);
    owns two(b);
} by {
    with (two(b)) {
        step();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: closing `with(two(b))` failed
```
