# Holding a zero-quantity child does not rule out a successful exchange

The parent owns zero units of the tail. A conservative write footprint
can include its bytes, but those bytes cannot justify a zero sample.

```c filename=guard.c
#include <stdatomic.h>

int take(atomic_int *p, int *data) {
    (void)data;
    return atomic_exchange(p, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "guard.c";

resource payload(data: int32*) {
    owns (0) of tail(data);
}

resource tail(data: int32*) {
    owns data[1];
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

int32 take(atomic_int* p, int32* data) {
    shares spin(p, data) as s;
    owns tail(data);
    ensures result == 0;
} by {
    step();
    with(s) {
        let { result: r } = step(atomic_exchange, { c: s.c });
        have r == 0;
    }
    step();
    close();
}
```

```expect
fail: could not establish `r == 0`
```
