# A local both arms free is usable once it is set again

The value `d` had at the join is freed, and the assignment replaces it.

```c filename=t.c
#include <stdlib.h>
int *get(void);
void drop_at(int **x);
int f(int c) {
    int *d = 0;
    int u = 0;
    d = get();
    if (c) {
        drop_at(&d);
    } else {
        drop_at(&d);
    }
    d = 0;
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
extern void drop_at(int32** x) {
    owns *x;
    requires *x != 0;
    consumes (*x)[0..1];
    consumes allocation(*x, 4);
    ensures *x == old(*x);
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
