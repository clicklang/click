# Two independent atomic exchanges

A second participant can clear the cell between the two exchanges.
Either result is possible. Each opening must restore the bit.

```c filename=pulse.c
#include <stdatomic.h>

int direct_pulse(atomic_int *p) {
    atomic_exchange(p, 1);
    return atomic_exchange(p, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "pulse.c";

resource bit(p: void*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
}

int32 direct_pulse(atomic_int* p) {
    shares bit(p) as b;
    ensures result == 0 or result == 1;
} by {
    with(b) {
        step(atomic_exchange, { c: b.c });
    }
    with(b) {
        let { result: r } = step(atomic_exchange, { c: b.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}
```

```expect
pass
```
