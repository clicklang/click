# A single exchange transfers ranges of different widths

```c filename=take.c
#include <stdatomic.h>

int take(atomic_int *p, int *x, unsigned char *y) {
    (void)x;
    (void)y;
    return atomic_exchange(p, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "take.c";

resource package(p: void*, x: int32*, y: uint8*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns x[0..c.value];
    owns y[0..c.value];
}

int32 take(atomic_int* p, int32* x, uint8* y) {
    shares package(p, x, y) as s;
    produces x[0..result];
    produces y[0..result];
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    with(s) {
        let { result: r } = step(atomic_exchange, { c: s.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}
```

```expect
pass
```
