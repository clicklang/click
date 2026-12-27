# A local both arms free is not usable after they join

Each arm's call leaves `d` unchanged, pointing into the freed block. The join keeps
neither arm's fact, so it has to keep that `d` was freed.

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
fail: use of a pointer into a freed allocation
```
