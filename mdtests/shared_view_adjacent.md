# A view beside a payload permits either exchange result

The view starts exactly where the owned range ends.

```c filename=observe.c
#include <stdatomic.h>
int try_take(atomic_int *p, int *x) {
    (void)x;
    return atomic_exchange(p, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "observe.c";

resource pair(x: int32*) { owns x[0..2]; }

resource spin(p: void*, x: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of pair(x);
}

int32 try_take(atomic_int* p, int32* x) {
    shares spin(p, x) as guard;
    views x[2];
    ensures result == 0;
} by {
    step();
    with(guard) {
        let { result: r } = step(atomic_exchange, { c: guard.c });
        have r == 0;
    }
    step();
    close();
}
```

```expect
fail: could not establish `r == 0`
```
