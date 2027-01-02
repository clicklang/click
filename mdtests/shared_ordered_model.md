# A shared invariant can have its own logical field

The child equations reverse declaration order. Neither child stores the
pivot, which stays between the lower and upper values throughout one
atomic exchange.

```c filename=ordered.c
#include <stdatomic.h>

int clear_low(atomic_int *x, atomic_int *y) {
    (void)y;
    return atomic_exchange(x, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "ordered.c";

resource ordered(x: void*, y: void*) {
    field high: int32;
    field pivot: int32;
    field low: int32;
    owns a: atomic_cell(x);
    owns b: atomic_cell(y);
    fact a.value == low;
    fact b.value == high;
    fact 0 <= low;
    fact low <= pivot;
    fact pivot <= high;
}

int32 clear_low(atomic_int* x, atomic_int* y) {
    shares ordered(x, y) as pair;
    ensures 0 <= result;
} by {
    step();
    with(pair) {
        let { result: r } = step(atomic_exchange, { c: pair.a });
        have 0 <= r;
        have r <= pair.pivot;
        have pair.pivot <= pair.b.value;
        have 0 <= pair.pivot;
        have 0 <= pair.b.value;
    }
    step();
    close();
}
```

```expect
pass
```
