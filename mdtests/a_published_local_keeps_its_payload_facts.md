# A published local keeps its payload facts

The control for
[publishing_a_local_forgets_its_value.md](publishing_a_local_forgets_its_value.md):
after the call `x` is known only through the payload it came back in.

```c filename=published.c
#include <pthread.h>
#include <stdatomic.h>

struct channel {
    atomic_int ready;
};

void take(struct channel *c, int *q) {
    while (atomic_load_explicit(&c->ready, memory_order_acquire) == 0) {
    }
    *q = 5;
}

int publish(struct channel *c) {
    int x = 2;
    atomic_init(&c->ready, 0);
    atomic_store_explicit(&c->ready, 1, memory_order_release);
    take(c, &x);
    return x;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "published.c";

resource cell(q: int32*) {
    owns *q;
    fact 2 <= *q;
}

void take(struct channel* c, int32* q) diverges {
    consumes subscriber(&c->ready, cell(q));
    produces cell(q);
} by {
    loop diverges {
        owns subscriber(&c->ready, cell(q));
    }
    unfold(cell(q));
    step();
    fold(cell(q));
    step_until(function.exit);
    close();
}

int32 publish(struct channel* c) diverges {
    consumes c->ready;
    requires aligned(&c->ready, 4);
    ensures 2 <= result;
} by {
    step();
    step();
    step(atomic_init, { payload: cell(&x) });
    fold(cell(&x));
    step();
    step();
    unfold(cell(&x));
    step();
    close();
}
```

```expect
pass
```
