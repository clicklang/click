# A publication right may not outlive its local flag

`atomic_init` spends the flag's storage on the publication rights. `start` packs
the subscriber right of its local flag into `right(h)` and returns it, so the
caller could wait on a flag whose lifetime has ended.

```c filename=a_publication_right_may_not_outlive_its_local_flag.c
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>

struct channel { atomic_int ready; int unused; };
struct holder { atomic_int *flag; int payload; };

void start(struct holder *h) {
    struct channel c;
    atomic_init(&c.ready, 0);
    h->flag = &c.ready;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_publication_right_may_not_outlive_its_local_flag.c";

resource ready_payload(h: struct holder*) {
    owns h->payload;
    fact h->payload == 42;
}

resource right(h: struct holder*) {
    owns h->flag;
    owns subscriber(h->flag, ready_payload(h));
}

void start(struct holder* h) {
    consumes h->flag;
    produces right(h);
} by {
    step();
    step(atomic_init, { payload: ready_payload(h) });
    step();
    fold(right(h));
    step_until(function.exit);
    close();
}
```

```expect
fail: the lifetime of local `c` ends while its complete storage is not owned here
```
