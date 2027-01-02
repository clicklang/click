# A containment descriptor does not supply its owner

The frame owns two adjacent ranges. The stated containment names
the only overlapping range, but its parent is absent.

```c filename=observe.c
#include <stdatomic.h>
int try_owned(atomic_int *p, int *x) {
    (void)x;
    return atomic_exchange(p, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "observe.c";

resource left(x: int32*) { owns x[0..1]; }
resource right(x: int32*) { owns x[1..2]; }

resource far(x: int32*) { owns x[2..3]; }

resource direct(p: void*, x: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns x[0..c.value];
}

int32 try_owned(atomic_int* p, int32* x) {
    shares direct(p, x) as guard;
    owns right(x);
    owns far(x);
    requires contains(left(x), memory(*x));
    ensures result == 0;
} by {
    step();
    with(guard) {
        let { result: r } = step(atomic_exchange, { c: guard.c });
        have r == 0;
    }
    step();
    close();
}
```

```expect
fail: could not establish `r == 0`
```
