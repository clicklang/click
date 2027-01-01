# Interference changes the second range too

```c filename=again.c
#include <stdatomic.h>

void again(atomic_int *p, int *x, unsigned char *y) {
    *y = 42;
    atomic_exchange(p, 1);
    while (!atomic_exchange(p, 0)) {}
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "again.c";

resource package(p: void*, x: int32*, y: uint8*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns x[0..c.value];
    owns y[0..c.value];
}

void again(atomic_int* p, int32* x, uint8* y) diverges {
    shares package(p, x, y) as s;
    owns *x;
    owns *y;
} by {
    step();
    have *y == 42;
    with(s) { step(atomic_exchange, { c: s.c }); }
    loop diverges {
        shares package(p, x, y) as s;
        initialize by close();
        maintain by {
            with(s) { step(atomic_exchange, { c: s.c }); }
        }
    }
    have *y == 42;
    step();
    close();
}
```

```expect
fail: could not establish `*y == 42`
```
