# A published resource cannot hold a borrow through another resource

`ready_payload` has no `views` of its own, but `inner` does.

```c filename=publication_payload_cannot_nest_a_borrow.c
#include <pthread.h>
#include <stdatomic.h>
struct channel { atomic_int ready; int n; int m; };
void start(struct channel *q) {
    atomic_init(&q->ready, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_payload_cannot_nest_a_borrow.c";
resource inner(q: struct channel*) {
    views q->n;
}
resource ready_payload(q: struct channel*) {
    owns inner(q);
    owns q->m;
}
void start(struct channel* q) {
    consumes q->ready;
    requires aligned(&q->ready, 4);
    produces publisher(&q->ready, ready_payload(q));
} by {
    step(atomic_init, { payload: ready_payload(q) });
    step();
    close();
}
```

```expect
fail: the published resource `ready_payload` must own everything it describes
```
