# A separation of two living objects outlives them

Two blocks alive together have different addresses. An address never changes,
so the separation, and the difference it gives, still hold once both are freed.

```c filename=t.c
#include <stdlib.h>
int f(void) {
    int *p = malloc(4);
    if (p == 0) { return 0; }
    int *q = malloc(4);
    if (q == 0) { free(p); return 0; }
    unsigned long u = (unsigned long)p;
    unsigned long v = (unsigned long)q;
    free(p);
    free(q);
    if (u == v) { return 5; }
    return 0;
}
```

```click
verifying "t.c";
int32 f() { ensures result == 0; } by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    step();
    branch { true => { step(); step(); close(); } false => {} }
    have separate(memory(p[0..1]), memory(q[0..1])) by { close(); }
    have (p as uint64) != (q as uint64) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
