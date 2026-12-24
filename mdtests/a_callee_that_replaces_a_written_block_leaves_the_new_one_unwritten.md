# A callee that replaces a written block leaves the new one unwritten

`renew` may free the block `top` wrote and store a fresh one in its place. The
resource holds the block as `uninitialized`, so `renew` is accepted, and what
`top` wrote says nothing about the block it reads afterwards.

```c filename=a_callee_that_replaces_a_written_block_leaves_the_new_one_unwritten.c
#include <stdlib.h>

struct holder { int *data; };

void renew(struct holder *p) {
    int *q;
    q = malloc(4);
    if (q == 0) return;
    free(p->data);
    p->data = q;
}

int top(struct holder *p) {
    p->data[0] = 1;
    renew(p);
    return p->data[0];
}
```

```click
resource held(p: struct holder*) {
    owns *p;
    owns allocation(p->data, 4);
    owns uninitialized(p->data[0..1]);
    fact separate(memory(*p), memory(p->data[0..1]));
}

verifying "a_callee_that_replaces_a_written_block_leaves_the_new_one_unwritten.c";

void renew(struct holder* p) {
    owns held(p);
} by {
    unfold(held(p));
    step();
    step();
    branch {
        true => {
            step();
            fold(held(p));
        }
        false => {}
    }
    step();
    step();
    fold(held(p));
}

int32 top(struct holder* p) {
    owns held(p);
    ensures result == result;
} by {
    unfold(held(p));
    step();
    fold(held(p));
    step();
    unfold(held(p));
    step_until(function.exit);
    fold(held(p));
    close();
}
```

```expect
fail: read of uninitialized storage
```
