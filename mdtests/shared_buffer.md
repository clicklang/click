# A shared buffer can carry its own length

The unknown extent of the buffer invalidates previous reads. The caller
still owns a separate integer throughout the acquisition.

```c filename=buffer.c
#include <stdatomic.h>

void take(atomic_int *p, int *n, int *data, int *x) {
    (void)n;
    (void)data;
    (void)x;
    while (!atomic_exchange(p, 0)) {}
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "buffer.c";

resource buffer(n: int32*, data: int32*) {
    owns *n;
    fact 0 <= *n;
    owns data[0..*n];
}

resource spin(p: void*, n: int32*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of buffer(n, data);
}

void take(atomic_int* p, int32* n, int32* data, int32* x) diverges {
    requires separate(memory(*n), memory(*x));
    shares spin(p, n, data) as guard;
    owns *x;
    produces buffer(n, data);
    ensures *x == old(*x);
} by {
    step();
    step();
    step();
    loop diverges {
        shares spin(p, n, data) as guard;
        owns *x;
        invariant *x == old(*x);
        initialize by close();
        maintain by {
            with(guard) { step(atomic_exchange, { c: guard.c }); }
        }
    }
    unfold(buffer(n, data));
    have 0 <= *n;
    fold(buffer(n, data));
    step();
    close();
}
```

```expect
pass
```
