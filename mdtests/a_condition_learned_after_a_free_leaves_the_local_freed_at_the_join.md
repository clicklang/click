# A condition learned after a free leaves the local freed at the join

The contract says that `d` is unchanged only when `c` is not zero, which only the first
arm knows. The free is before the branch.

```c filename=t.c
#include <stdlib.h>
int *get(void);
void drop_if(int **x, int k);
int f(int c) {
    int *d = 0;
    int u = 0;
    d = get();
    drop_if(&d, c);
    if (c) {
        u = 1;
    } else {
        d = 0;
    }
    u = d == 0;
    return u;
}
```

```click
verifying "t.c";

extern int32* get() {
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}
extern void drop_if(int32** x, int32 k) {
    owns *x;
    requires *x != 0;
    consumes (*x)[0..1];
    consumes allocation(*x, 4);
    ensures k != 0 implies *x == old(*x);
}

int32 f(int32 c) {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
