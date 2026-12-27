# An acquire load forgets the payload at entry

The publisher may write the payload after `take` is called and before it stores
the flag, so the value the contract names at entry is not the one received.
[publication_one_shot_handoff.md](publication_one_shot_handoff.md) is the
control: it relies on what the payload's resource states.

```c filename=publication_load_forgets_the_entry_payload_rejected.c
#include <pthread.h>
#include <stdatomic.h>
struct channel { atomic_int ready; int payload; };
int take(struct channel *c) {
    while (atomic_load_explicit(&c->ready, memory_order_acquire) == 0) {
    }
    return c->payload;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_load_forgets_the_entry_payload_rejected.c";
resource published(c: struct channel*) { owns c->payload; }
int32 take(struct channel* c) diverges {
    consumes subscriber(&c->ready, published(c));
    produces published(c);
    ensures result == old(c->payload);
} by {
    loop diverges {
        owns subscriber(&c->ready, published(c));
    }
    unfold(published(c));
    step();
    fold(published(c));
    close();
}
```

```expect
fail: result == old(c->payload)
```
