# A nested payload cannot return a range overlapping a retained cell

```c filename=guard.c
#include <stdatomic.h>

void lock(atomic_int *p, int *data) {
    (void)data;
    while (!atomic_exchange(p, 0)) {}
}

void again(atomic_int *p, int *data) {
    lock(p, data);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "guard.c";

resource tail(data: int32*) { owns data[1]; }
resource pair(data: int32*) {
    owns *data;
    owns tail(data);
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of pair(data);
}

void lock(atomic_int* p, int32* data) diverges {
    shares spin(p, data) as s;
    produces pair(data);
} by {
    step();
    loop diverges {
        shares spin(p, data) as s;
        initialize by close();
        maintain by {
            with(s) { step(atomic_exchange, { c: s.c }); }
        }
    }
    step();
    close();
}

void again(atomic_int* p, int32* data) diverges {
    shares spin(p, data) as s;
    owns data[1];
    produces pair(data);
} by {
    step(lock, { s: s });
    step();
    close();
}
```

```expect
fail: a shared call cannot produce memory still held by its caller
```
