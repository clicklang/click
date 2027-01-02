# A stable view rules out acquisition of an overlapping payload

A view of the second integer or the whole pair excludes a positive
unit of the pair. A view of the first integer and a folded owner of
the pair each exclude a nonempty direct range. In each case the
exchange must observe zero.

```c filename=observe.c
#include <stdatomic.h>
int try_take(atomic_int *p, int *x) {
    (void)x;
    return atomic_exchange(p, 0);
}

int try_folded(atomic_int *p, int *x) {
    (void)x;
    return atomic_exchange(p, 0);
}

int try_direct(atomic_int *p, int *x) {
    (void)x;
    return atomic_exchange(p, 0);
}

int try_owned(atomic_int *p, int *x) {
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

resource direct(p: void*, x: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns x[0..c.value];
}

int32 try_take(atomic_int* p, int32* x) {
    shares spin(p, x) as guard;
    views x[1];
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

int32 try_folded(atomic_int* p, int32* x) {
    shares spin(p, x) as guard;
    views pair(x);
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

int32 try_direct(atomic_int* p, int32* x) {
    shares direct(p, x) as guard;
    views *x;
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

int32 try_owned(atomic_int* p, int32* x) {
    shares direct(p, x) as guard;
    owns pair(x);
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
pass
```
