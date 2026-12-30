# Restoring the available bit requires the permit

```c filename=spin.c
#include <stdatomic.h>

void unlock(atomic_int *p) {
    atomic_exchange(p, 1);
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

void unlock(atomic_int* p) {
    shares spin(p) as s;
} by {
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
