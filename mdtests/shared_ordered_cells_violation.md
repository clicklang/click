# Zeroing the upper cell can break the ordering

```c filename=ordered.c
#include <stdatomic.h>

int reset_high(atomic_int *x, atomic_int *y) {
    (void)x;
    return atomic_exchange(y, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "ordered.c";

resource ordered(x: void*, y: void*) {
    owns a: atomic_cell(x);
    owns b: atomic_cell(y);
    fact 0 <= a.value;
    fact a.value <= b.value;
}

int32 reset_high(atomic_int* x, atomic_int* y) {
    shares ordered(x, y) as pair;
} by {
    step();
    with(pair) { step(atomic_exchange, { c: pair.b }); }
    step();
    close();
}
```

```expect
fail: fact 2 of 2 of the resource body is not established
```
