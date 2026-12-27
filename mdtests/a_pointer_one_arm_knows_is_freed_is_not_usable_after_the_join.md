# A pointer one arm knows is freed is not usable after the join

Both arms free `d` and end in one state. Only the first knows that `v` is the freed
pointer.

```c filename=t.c
#include <stdlib.h>
int *get(void);
int *pick(int *x, int c);
void drop(int *x);
int f(int c) {
    int *d = 0;
    int *v = 0;
    int u = 0;
    d = get();
    v = pick(d, c);
    if (c) {
        drop(d);
    } else {
        drop(d);
    }
    u = v == 0;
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
extern int32* pick(int32* x, int32 c) {
    ensures c != 0 implies result == x;
}
extern void drop(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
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
