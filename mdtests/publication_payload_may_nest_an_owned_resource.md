# A published resource may own memory through another resource

Everything `ready_payload` describes is handed over: what `inner` owns, and the
abstract `permit`, which has no body and so no `views`.

```c filename=publication_payload_may_nest_an_owned_resource.c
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
verifying "publication_payload_may_nest_an_owned_resource.c";
abstract resource permit();
resource inner(q: struct channel*) {
    owns q->n;
}
resource ready_payload(q: struct channel*) {
    owns inner(q);
    owns permit();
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
pass
```
