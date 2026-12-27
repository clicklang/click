# A parameter apart from the compared one is usable after the join

Only `p` was found equal to the freed pointer. The other parameter lies in the
same block of caller memory and stays usable.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *d, int *e) {
    if (p == d) {
        free(d);
    } else {
        free(d);
    }
    return e == 0;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* d, int32* e) {
    consumes d[0..2];
    consumes allocation(d, 8);
    requires d != 0;
    ensures true;
} by {
    branch {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
