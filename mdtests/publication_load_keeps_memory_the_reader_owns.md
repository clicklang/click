# An acquire load keeps what the reader knows about its own memory

The producer may write the payload until the load, so the load forgets it.
`count` belongs to the reader, and no fact has to separate it from the payload.

```c filename=publication_load_keeps_memory_the_reader_owns.c
#include <pthread.h>
#include <stdatomic.h>
struct channel { atomic_int ready; int payload; };
int peek(struct channel *q, int *count) {
    int seen;
    *count = 5;
    seen = atomic_load_explicit(&q->ready, memory_order_acquire);
    return *count;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_load_keeps_memory_the_reader_owns.c";
resource ready_payload(channel: struct channel*) {
    owns channel->payload;
}
int32 peek(struct channel* q, int32* count) {
    consumes subscriber(&q->ready, ready_payload(q));
    owns *count;
    ensures result == 5;
}
```

```expect
pass
```
