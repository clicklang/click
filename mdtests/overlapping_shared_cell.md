# A shared child excludes a plain write through the same address

```c filename=pulse.c
#include <stdatomic.h>
int exchange_bit(atomic_int *p, int v) {
    *((int*)p) = 2;
    return atomic_exchange(p, v);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "pulse.c";

resource bit(p: void*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
}

int32 exchange_bit(atomic_int* p, int32 v) {
    shares bit(p) as b;
    owns *(p as (int32*));
    requires v == 0 or v == 1;
    ensures result == 0 or result == 1;
} by {
    step();
    with(b) {
        let { result: r } = step(atomic_exchange, { c: b.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}
```

```expect
fail: overlapping owned memory resource facts
```
