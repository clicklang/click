# Acquiring a payload would overlap the last element held by the caller


```c filename=guard.c
#include <stdatomic.h>

void lock(atomic_int *p, int *data) {
    (void)data;
    while (!atomic_exchange(p, 0)) {
    }
}

void again(atomic_int *p, int *data) {
    lock(p, data);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "guard.c";

resource payload(data: int32*) {
    owns data[0..2];
    fact *data >= 0;
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

void lock(atomic_int* p, int32* data) diverges {
    shares spin(p, data) as s;
    produces payload(data);
} by {
    step();
    loop diverges {
        shares spin(p, data) as s;
        initialize by close();
        maintain by {
            with(s) {
                let { result: r } = step(atomic_exchange, { c: s.c });
                have r == 0 or r == 1;
            }
        }
    }
    step();
    close();
}

void again(atomic_int* p, int32* data) diverges {
    shares spin(p, data) as s;
    owns data[1];
    produces payload(data);
} by {
    step(lock, { s: s });
    step();
    close();
}
```

```expect
fail: a shared call cannot produce memory still held by its caller
```
