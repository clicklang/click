# A worker and its parent update different parts of one shared invariant

```c filename=concurrent.c
#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>

struct bounds { atomic_int low, high; };

void *reset(void *arg) {
    struct bounds *v = arg;
    atomic_exchange(&v->low, 0);
    return arg;
}

int widen(struct bounds *v) {
    pthread_t worker;
    if (pthread_create(&worker, NULL, reset, v)) return 0;
    atomic_exchange(&v->high, 2147483647);
    pthread_join(worker, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "concurrent.c";

resource ordered(x: void*, y: void*) {
    owns a: atomic_cell(x);
    owns b: atomic_cell(y);
    fact 0 <= a.value;
    fact a.value <= b.value;
}

void* reset(void* arg) {
    requires arg != 0;
    requires defined(&(arg as (struct bounds*))->low);
    requires defined(&(arg as (struct bounds*))->high);
    shares ordered(&(arg as (struct bounds*))->low, &(arg as (struct bounds*))->high) as pair;
    ensures result == arg;
} by {
    step();
    step();
    with(pair) {
        have 0 <= pair.b.value;
        step(atomic_exchange, { c: pair.a });
    }
    step();
    close();
}

int32 widen(struct bounds* v) {
    requires v != 0;
    requires defined(&v->low);
    requires defined(&v->high);
    shares ordered(&v->low, &v->high) as pair;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    with(pair) {
        step(atomic_exchange, { c: pair.b });
    }
    step();
    step();
    close();
}
```

```expect
pass
```
