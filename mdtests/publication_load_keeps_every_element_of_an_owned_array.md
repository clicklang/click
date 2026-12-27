# An acquire load keeps every element of an owned array

The payload covers `c->p` and what it points to, so its publisher may have
written anywhere `take` does not own. `take` owns `c->items[0..4]`.

```c filename=keep.c
#include <pthread.h>
#include <stdatomic.h>
struct channel { atomic_int ready; int *p; int items[4]; };
void take(struct channel *c) {
    while (atomic_load_explicit(&c->ready, memory_order_acquire) == 0) {
    }
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "keep.c";
resource cell(p: int32*) { owns *p; }
resource published(c: struct channel*) {
    owns c->p;
    owns cell(c->p);
}
void take(struct channel* c) diverges {
    consumes subscriber(&c->ready, published(c));
    produces published(c);
    owns c->items[0..4];
    ensures c->items[1] == old(c->items[1]);
} by {
    loop diverges {
        owns subscriber(&c->ready, published(c));
    }
    step();
    close();
}
```

```expect
pass
```
