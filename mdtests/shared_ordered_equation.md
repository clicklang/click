# Updating a common field must satisfy both child equations

The exchange changes the first cell. A single new value for the model
must still describe the second cell.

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
    field v: int32;
    owns a: atomic_cell(x);
    owns b: atomic_cell(y);
    fact a.value == v;
    fact b.value == v;
    fact 0 <= v;
}

int32 clear_low(atomic_int* x, atomic_int* y) {
    shares ordered(x, y) as pair;
    ensures 0 <= result;
} by {
    step();
    with(pair) {
        step(atomic_exchange, { c: pair.a });
    }
    step();
    close();
}
```

```expect
fail: child `b` field `value` is not proven equal
```
