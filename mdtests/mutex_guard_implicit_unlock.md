# Runtime and verified unlocks accept an unambiguous folded input

```c filename=mutex_guard_implicit_unlock.c
#include <pthread.h>
struct box { pthread_mutex_t mu; int item; int hint; };
void take(struct box *p) { pthread_mutex_lock(&p->mu); }
void give(struct box *p) { pthread_mutex_unlock(&p->mu); }
int run(struct box *p) {
    pthread_mutex_init(&p->mu, 0);
    take(p);
    pthread_mutex_unlock(&p->mu);
    pthread_mutex_lock(&p->mu);
    give(p);
    pthread_mutex_destroy(&p->mu);
    return p->hint;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_implicit_unlock.c";

resource contents(p: struct box*) {
    field item: int32;
    owns p->item;
    fact p->item == item;
}

void take(struct box *p) {
    owns access: mutex_use(&p->mu, contents(p));
    produces held: mutex_guard(&p->mu);
    produces data: contents(p);
} by {
    let { guard: g, state: data } = step(pthread_mutex_lock, { access: access });
    step();
    close();
}

void give(struct box *p) {
    views p->hint;
    consumes data: contents(p);
    owns access: mutex_use(&p->mu, contents(p));
    consumes held: mutex_guard(&p->mu);
} by {
    step();
    step();
    close();
}

int32 run(struct box *p) {
    owns p->mu;
    owns p->hint;
    requires aligned(&p->mu, 8);
    consumes initial: contents(p);
    produces restored: contents(p);
    ensures result == old(p->hint);
} by {
    let { lifetime: life } = step(pthread_mutex_init, { state: initial });
    let { held: first, data: got } = step(take, { access: life });
    step();
    let { guard: second, state: current } = step(pthread_mutex_lock, { access: life });
    step(give, { access: life, held: second, data: current });
    let { state: restored } = step(pthread_mutex_destroy, { lifetime: life });
    step();
    close();
}
```

```expect
pass
```
