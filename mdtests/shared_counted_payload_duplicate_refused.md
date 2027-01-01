# A sampled quantity cannot supply a second payload

```c filename=guard.c
#include <stdatomic.h>

int take(atomic_int *p, int *data) {
    (void)data;
    return atomic_exchange(p, 0);
}

int again(atomic_int *p, int *data) {
    return take(p, data);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "guard.c";

resource payload(data: int32*) {
    owns *data;
    fact *data >= 0;
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

int32 take(atomic_int* p, int32* data) {
    shares spin(p, data) as s;
    produces result of payload(data);
    ensures result == 0 or result == 1;
} by {
    step();
    with(s) {
        let { result: r } = step(atomic_exchange, { c: s.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}

int32 again(atomic_int* p, int32* data) {
    shares spin(p, data) as s;
    owns payload(data);
    produces result of payload(data);
} by {
    step(take, { s: s });
    step();
    close();
}
```

```expect
fail: a shared call cannot produce memory still held by its caller
```
