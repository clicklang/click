# A freed block is not separate from a later one

`q` can be given the address `p` had. The two are different objects, but only
one of them is alive, so they are not separate. The program is correct as it
stands; only the claim in its proof is false.

```c filename=t.c
#include <stdlib.h>
int f(void) {
    int *p = malloc(4);
    if (p == 0) { return 0; }
    free(p);
    int *q = malloc(4);
    if (q == 0) { return 0; }
    free(q);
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
    step();
    branch { true => { step(); close(); } false => {} }
    have separate(memory(q[0..1]), memory(p[0..1])) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(memory(q[0..1]), memory(p[0..1]))`
```
