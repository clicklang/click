# One lock transfers a nested payload and an independent array

The two owned resources travel through one atomic exchange. The array
length comes from the caller, and the integer is inside a nested owner.

```c filename=pair.c
#include <stdatomic.h>

void lock(atomic_int *p, int *x, unsigned char *buf, int n) {
    (void)x;
    (void)buf;
    (void)n;
    while (!atomic_exchange(p, 0)) {}
}

void unlock(atomic_int *p, int *x, unsigned char *buf, int n) {
    (void)x;
    (void)buf;
    (void)n;
    atomic_exchange(p, 1);
}

void set(atomic_int *p, int *x, unsigned char *buf, int n) {
    lock(p, x, buf, n);
    *x = 17;
    buf[0] = 42;
    unlock(p, x, buf, n);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "pair.c";

resource integer(x: int32*) { owns *x; }
resource box(x: int32*) { owns integer(x); }
resource bytes(buf: uint8*, n: int32) { owns buf[0..n]; }

resource spin(p: void*, x: int32*, buf: uint8*, n: int32) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of box(x);
    owns (c.value) of bytes(buf, n);
}

void lock(atomic_int* p, int32* x, uint8* buf, int32 n) diverges {
    shares spin(p, x, buf, n) as s;
    produces box(x);
    produces bytes(buf, n);
} by {
    step();
    step();
    step();
    loop diverges {
        shares spin(p, x, buf, n) as s;
        initialize by close();
        maintain by {
            with(s) { step(atomic_exchange, { c: s.c }); }
        }
    }
    step();
    close();
}

void unlock(atomic_int* p, int32* x, uint8* buf, int32 n) {
    shares spin(p, x, buf, n) as s;
    consumes box(x);
    consumes bytes(buf, n);
} by {
    step();
    step();
    step();
    with(s) { step(atomic_exchange, { c: s.c }); }
    step();
    close();
}

void set(atomic_int* p, int32* x, uint8* buf, int32 n) diverges {
    requires n > 0;
    shares spin(p, x, buf, n) as s;
} by {
    step(lock, { s: s });
    unfold(box(x));
    unfold(integer(x));
    unfold(bytes(buf, n));
    step();
    step();
    have *x == 17;
    have buf[0] == 42;
    fold(integer(x));
    fold(box(x));
    fold(bytes(buf, n));
    step(unlock, { s: s });
    step();
    close();
}
```

```expect
pass
```
