# A new payload need only satisfy its invariant

```c filename=guard.c
#include <stdatomic.h>

void again(atomic_int *p, int *data) {
    *data = 42;
    atomic_exchange(p, 1);
    while (!atomic_exchange(p, 0)) {}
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

void again(atomic_int* p, int32* data) diverges {
    shares spin(p, data) as s;
    owns payload(data);
} by {
    unfold(payload(data));
    step();
    fold(payload(data));
    with(s) {
        step(atomic_exchange, { c: s.c });
    }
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
    unfold(payload(data));
    have *data >= 0;
    have *data == 42;
    fold(payload(data));
    step();
    close();
}
```

```expect
fail: could not establish `*data == 42`
```
