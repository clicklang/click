# A direct exchange transfers the final sample out of a loop

```c filename=spin.c
#include <stdatomic.h>
void lock(atomic_int *p) {
    while (!atomic_exchange(p, 0)) {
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

void lock(atomic_int* p) diverges {
    shares spin(p) as s;
    produces permit(p);
} by {
    loop diverges {
        shares spin(p) as s;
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
```

```expect
pass
```
