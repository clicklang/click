# Publishing a payload requires its ownership

```c filename=guard.c
#include <stdatomic.h>

void unlock(atomic_int *p, int *data) {
    (void)data;
    atomic_exchange(p, 1);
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

void unlock(atomic_int* p, int32* data) {
    shares spin(p, data) as s;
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
fail: fold requires ownership of the complete instance body
```
