# A parameter one arm compared equal to a freed one is freed after the join

In the first arm `p` points into the block that `free(d)` ends. The join keeps
no fact from the arm, so it must keep that `p` may be freed.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *d) {
    if (p == d) {
        free(d);
    } else {
        free(d);
        p = 0;
    }
    return p == 0;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* d) {
    consumes d[0..2];
    consumes allocation(d, 8);
    requires d != 0;
    ensures true;
} by {
    branch {
        true => { step(); }
        false => { step(); step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
