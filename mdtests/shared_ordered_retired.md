# A folded share cannot read a model retired by the previous opening

The first exchange puts zero in the lower cell. After another opening,
a bare field must not recover that obsolete value from the proof history.

```c filename=ordered.c
#include <stdatomic.h>

int widen(atomic_int *x, atomic_int *y) {
    atomic_exchange(x, 0);
    return atomic_exchange(y, 2147483647);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "ordered.c";

resource ordered(x: void*, y: void*) {
    field high: int32;
    field low: int32;
    owns a: atomic_cell(x);
    owns b: atomic_cell(y);
    fact a.value == low;
    fact b.value == high;
    fact 0 <= low;
    fact low <= high;
}

int32 widen(atomic_int* x, atomic_int* y) {
    shares ordered(x, y) as pair;
    ensures 0 <= result;
} by {
    with(pair) {
        step(atomic_exchange, { c: pair.a });
    }
    with(pair) {
        let { result: r } = step(atomic_exchange, { c: pair.b });
        have 0 <= pair.a.value;
        have pair.a.value <= r;
        have 0 <= r;
    }
    have pair.low == 0;
    step();
    close();
}
```

```expect
fail: `pair.low` reads a field of `pair`, which is not held here
```
