# A published block nobody receives is leaked

`run` publishes a block and drops the right to receive it, so no contract
accounts for the block.

```c filename=a_published_block_nobody_receives_is_leaked.c
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdlib.h>
struct channel { atomic_int ready; int* payload; };
int run(struct channel *channel) {
    int* p = malloc(4);
    if (p == 0) return 0;
    *p = 1;
    atomic_init(&channel->ready, 0);
    channel->payload = p;
    atomic_store_explicit(&channel->ready, 1, memory_order_release);
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_published_block_nobody_receives_is_leaked.c";

resource ready_payload(channel: struct channel*) {
    owns channel->payload;
    owns allocation(channel->payload, 4);
    owns *channel->payload;
}

int32 run(struct channel* channel) {
    consumes channel->ready;
    consumes channel->payload;
    requires aligned(&channel->ready, 4);
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    step(atomic_init, { payload: ready_payload(channel) });
    step();
    fold(ready_payload(channel));
    step_until(function.exit);
    close();
}
```

```expect
fail: may still own a live allocation
```
