# A shared ordering across two atomic cells

The first exchange needs the unchanged upper bound to restore the
ordering. The second function widens both bounds in separate openings.
Each exchange can rely on the ordering at its own entry.

```c filename=ordered.c
#include <stdatomic.h>

int clear_low(atomic_int *x, atomic_int *y) {
    (void)y;
    return atomic_exchange(x, 0);
}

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

int32 clear_low(atomic_int* x, atomic_int* y) {
    shares ordered(x, y) as pair;
    ensures 0 <= result;
} by {
    step();
    with(pair) {
        let { result: r } = step(atomic_exchange, { c: pair.a });
        have 0 <= r;
        have r <= pair.b.value;
        have 0 <= pair.b.value;
    }
    step();
    close();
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
    step();
    close();
}
```

```expect
pass
```
