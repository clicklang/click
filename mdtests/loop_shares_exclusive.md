# An exclusive loop binder cannot rename a shared input

```c filename=spin.c
#include <stdatomic.h>

int try_lock(atomic_int *p) {
    return atomic_exchange(p, 0);
}

void lock(atomic_int *p) {
    while (!try_lock(p)) {
    }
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
    produces result of permit(p);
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

void lock(atomic_int* p) diverges {
    shares spin(p) as s;
    produces permit(p);
} by {
    loop diverges {
        owns other: spin(p);
        initialize by close();
        maintain by {
            step(try_lock, { s: other });
        }
    }
    step();
    close();
}
```

```expect
fail: cannot rebind a shared input
```
