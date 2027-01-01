# A locally lent invariant loses its old model on recovery

```c filename=pulse.c
#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>

void *pulse(void *arg) {
    atomic_int *p = arg;
    atomic_exchange(p, 1);
    return arg;
}

int run(atomic_int *p) {
    pthread_t t;
    if (pthread_create(&t, NULL, pulse, p)) return 0;
    pthread_join(t, NULL);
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
    ensures result == arg;
} by {
    step();
    step();
    with(b) { step(atomic_exchange, { c: b.c }); }
    step();
    close();
}

int32 run(atomic_int* p) {
    owns b: bit(p);
    requires b.c.value == 0;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    step();
    have b.c.value == 0;
    have call(pthread_join, 0).completion.result == p by close();
    step();
    close();
}
```

```expect
fail: could not establish `b.c.value == 0`
```
