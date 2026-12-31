# The parent cannot return its shared input while its worker is live

```c filename=pulse.c
#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>

void *pulse(void *arg) {
    atomic_int *p = arg;
    atomic_exchange(p, 1);
    return NULL;
}

int run(atomic_int *p) {
    pthread_t t;
    if (pthread_create(&t, NULL, pulse, p)) return 0;
    atomic_exchange(p, 0);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pulse.c";

resource bit(p: void*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
}

void* pulse(void* arg) {
    shares bit(arg) as b;
    ensures result == 0;
} by {
    step();
    step();
    with(b) { step(atomic_exchange, { c: b.c }); }
    step();
    close();
}

int32 run(atomic_int* p) {
    shares bit(p) as b;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    with(b) { step(atomic_exchange, { c: b.c }); }
    step();
    close();
}
```

```expect
fail: a function cannot return with a live pthread completion right
```
