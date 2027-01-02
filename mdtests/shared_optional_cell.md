# A guarded cell can be empty even when its quantity is positive

```c filename=stack.c
#include <stdatomic.h>

struct node { struct node *next; };

int give(atomic_int *p, struct node *n) {
    (void)n;
    return atomic_exchange(p, 1);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "stack.c";

resource maybe(n: struct node*) {
    if n != 0 {
        owns n->next;
    }
}

resource spin(p: void*, n: struct node*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of maybe(n);
}

int32 give(atomic_int* p, struct node* n) {
    requires n == 0;
    shares spin(p, n) as guard;
    consumes maybe(n);
    produces result of maybe(n);
    ensures result == 0;
} by {
    step();
    with(guard) {
        let { result: r } = step(atomic_exchange, { c: guard.c });
        have r == 0;
    }
    step();
    close();
}
```

```expect
fail: could not establish `r == 0`
```
