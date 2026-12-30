# A loop may not unwrite what `memset` wrote

Each pass leaves `p[0]` unwritten, so the loop does not keep it.

```c filename=a_loop_may_not_unwrite_what_memset_wrote.c
#include <string.h>
void clear(short *q);
int f(short *p, int n) {
    int i = 0;
    memset(p, 0, 6);
    while (i < n) { clear(p); i = i + 1; }
    return p[0];
}
```

```click
verifying "a_loop_may_not_unwrite_what_memset_wrote.c";
import click::c::string;

extern void clear(int16* q) {
    consumes q[0..1];
    produces uninitialized(q[0..1]);
}

int32 f(int16* p, int32 n) {
    requires 0 <= n;
    consumes uninitialized(p[0..4]);
} by {
    step();
    step();
    step();
    loop {
        owns p[0..4];
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
