# A required payload value is stale once the payload is received

The producer may store to the payload before it publishes, so what the consumer
was told about it beforehand says nothing about the memory it receives.

```c filename=publication_load_forgets_a_required_payload_value.c
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
struct channel { atomic_int ready; int payload; };
int take(struct channel *q) {
    int seen;
    seen = atomic_load_explicit(&q->ready, memory_order_acquire);
    if (seen != 0) {
        return q->payload;
    }
    return 3;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_load_forgets_a_required_payload_value.c";

resource ready_payload(channel: struct channel*) {
    owns channel->payload;
}
int32 take(struct channel *q) {
    consumes subscriber(&q->ready, ready_payload(q));
    requires q->payload == 3;
    ensures result == 3;
} by {
    step(); step(); step();
    branch {
        true => { unfold(ready_payload(q)); step(); close(); }
        false => { }
    }
    step(); close();
}
```

```expect
fail: ensures result == 3
```
