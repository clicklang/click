# A new block a loop passed on as an integer is not compared with a stale pointer

`k` is the new block's address. The loop copies it to a local of its own and makes
it a pointer again.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int *make(void);
int f(int *r) {
    int *m = make();
    uintptr_t k = (uintptr_t)m;
    int *z = r;
    int i = 0;
    while (i < 1) {
        uintptr_t x = k;
        z = (int *)x;
        i = i + 1;
    }
    int same = z == r;
    free(m);
    return same;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32* r) {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
