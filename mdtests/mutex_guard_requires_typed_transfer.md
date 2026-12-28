# A bare guard transfer cannot discard a protected payload

```c filename=mutex_guard_requires_typed_transfer.c
#include <pthread.h>
struct box { pthread_mutex_t mu; int item; };
void put_back(struct box *p) { pthread_mutex_unlock(&p->mu); }
void run(struct box *p) {
    pthread_mutex_lock(&p->mu);
    put_back(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_requires_typed_transfer.c";

resource contents(p: struct box*) {
    field item: int32;
    owns p->item;
    fact p->item == item;
}

void put_back(struct box *p) {
    owns access: mutex_use(&p->mu);
    consumes held: mutex_guard(&p->mu);
} by {
    step();
    step();
    close();
}

void run(struct box *p) {
    owns access: mutex_use(&p->mu, contents(p));
} by {
    let { guard: g, state: data } = step(pthread_mutex_lock, { access: access });
    step(put_back, { access: access, held: g });
    step();
    close();
}
```

```expect
fail: transferring a guard for a protected mutex requires its payload type
```
