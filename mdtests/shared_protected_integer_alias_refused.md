# The atomic flag cannot also be protected as an integer

The shared child and the ordinary memory input resolve to one address.

```c filename=guard.c
#include <stdatomic.h>

void init(atomic_int *p, int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void lock(atomic_int *p, int *data) {
    (void)data;
    while (!atomic_exchange(p, 0)) {
    }
}

void unlock(atomic_int *p, int *data) {
    (void)data;
    atomic_exchange(p, 1);
}

void set(atomic_int *p, int *data) {
    lock(p, data);
    *data = 42;
    unlock(p, data);
}

void run(atomic_int *p, int *data) {
    init(p, data);
    set(p, data);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "guard.c";

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns data[0..c.value];
}

void unlock(atomic_int* p, int32* data) {
    shares spin(p, data) as s;
    consumes *data;
    requires data == (p as (int32*));
} by {
    step();
    with(s) {
        step(atomic_exchange, { c: s.c });
    }
    step();
    close();
}

```

```expect
fail: overlapping owned memory resource facts
```
