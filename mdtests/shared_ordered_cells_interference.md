# A sibling is fresh even when the second exchange targets the other cell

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
    owns a: atomic_cell(x);
    owns b: atomic_cell(y);
    fact 0 <= a.value;
    fact a.value <= b.value;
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
        have pair.a.value == 0;
        have pair.a.value <= r;
        have 0 <= r;
    }
    step();
    close();
}
```

```expect
fail: could not establish `pair.a.value == 0`
```
