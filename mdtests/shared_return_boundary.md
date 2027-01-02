# A shared return owes separation from both retained owners

The two folded owners name the same block as the acquired payload.
The caller supplies the boundary explicitly at the call.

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

resource tail(data: int32*) { owns data[2..3]; }
resource last(data: int32*) { owns data[3..4]; }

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
    owns tail(data);
    owns last(data);
    requires separate(memory(data[0..2]), last(data) * tail(data));
    produces payload(data);
} by {
    step(lock, { s: s }) by { close(); }
    step();
    close();
}
```

```expect
pass
```
