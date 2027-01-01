# A local shared loan prevents exclusive access until join

```c filename=pulse.c
#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>

void *use(void *p) { return p; }

int run(atomic_int *p) {
    pthread_t t;
    if (pthread_create(&t, NULL, use, p) != 0) return 0;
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

void* use(void* p) {
    shares bit(p) as b;
    ensures result == p;
} by {
    step();
    close();
}

int32 run(atomic_int* p) {
    owns b: bit(p);
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    let { c: cell } = unfold(b);
}
```

```expect
fail: use `with` around one atomic call for a shared input
```
