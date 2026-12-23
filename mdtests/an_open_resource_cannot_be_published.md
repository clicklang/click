# A resource open in a `with` block cannot be published

`producer` stores 7, publishes `ready_payload(channel)` while its body is open,
and only then stores 42. The consumer may read 7, and the second store races
with that read. The accepted order, which stores 42 and then publishes, is
`mdtests/publication_one_shot_handoff.md`.

```c filename=an_open_resource_cannot_be_published.c
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>

struct channel {
    atomic_int ready;
    int payload;
};

void *producer(void *argument) {
    struct channel *channel = argument;
    channel->payload = 7;
    atomic_store_explicit(&channel->ready, 1, memory_order_release);
    channel->payload = 42;
    return NULL;
}

int consume(struct channel *channel) {
    while (atomic_load_explicit(&channel->ready, memory_order_acquire) == 0) {
    }
    return channel->payload;
}

int publish_once(struct channel *channel) {
    pthread_t thread;
    int value;

    atomic_init(&channel->ready, 0);
    if (pthread_create(&thread, NULL, producer, channel) != 0) return -1;
    value = consume(channel);
    (void)pthread_join(thread, NULL);
    return value;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "an_open_resource_cannot_be_published.c";

resource ready_payload(channel: struct channel*) {
    owns channel->payload;
    fact channel->payload == 42;
}

void* producer(void* argument) {
    consumes publisher(
        &(argument as (struct channel *))->ready,
        ready_payload(argument as (struct channel *))
    );
    consumes ready_payload(argument as (struct channel *));
    ensures result == 0;
} by {
    step();
    step();
    with(ready_payload(channel)) { step(); step(); step(); }
    step();
    close();
}

int32 consume(struct channel* channel) diverges {
    consumes subscriber(&channel->ready, ready_payload(channel));
    produces ready_payload(channel);
    ensures result == 42;
} by {
    loop diverges {
        owns subscriber(&channel->ready, ready_payload(channel));
    }
    unfold(ready_payload(channel));
    step();
    fold(ready_payload(channel));
    close();
}

int32 publish_once(struct channel* channel) diverges {
    consumes channel->ready;
    consumes ready_payload(channel);
    requires aligned(&channel->ready, 4);
    ensures result == 42 or result == -1;
} by {
    step();
    step();
    step(atomic_init, { payload: ready_payload(channel) });
    step();
    branch {
        true => {
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    step();
    unfold(ready_payload(channel));
    step();
    close();
}
```

```expect
fail: population body is open
```
