# Keeping part of a payload excludes a successful exchange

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
    owns data[0..2];
    fact *data >= 0;
}

resource tail(data: int32*) {
    owns data[1];
}

resource next(data: int32*) { owns data[2..3]; }

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

int32 take(atomic_int* p, int32* data) {
    shares spin(p, data) as s;
    owns tail(data);
    owns next(data);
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
pass
```
