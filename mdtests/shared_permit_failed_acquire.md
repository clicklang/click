# A failed try cannot produce a permit

```c filename=spin.c
#include <stdatomic.h>

int try_lock(atomic_int *p) {
    return atomic_exchange(p, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "spin.c";

abstract resource permit(p: void*);

resource spin(p: void*) {
    owns c: atomic_cell(p);
    owns (c.value) of permit(p);
    fact c.value == 0 or c.value == 1;
}

int32 try_lock(atomic_int* p) {
    shares spin(p) as s;
    produces permit(p);
    ensures result >= 0;
    ensures result == 0 or result == 1;
} by {
    with(s) {
        let { result: r } = step(atomic_exchange, { c: s.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}
```

```expect
fail: missing resource fact `owns permit(p)`
```
