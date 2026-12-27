# A field both arms free is usable once it is set again

The store replaces the freed pointer.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int *get(void);
void drop_box(struct box *b);
int f(struct box *b, int c) {
    int *m;
    int u;
    m = get();
    b->p = m;
    if (c) {
        drop_box(b);
    } else {
        free(m);
    }
    b->p = 0;
    u = b->p == 0;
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
extern void drop_box(struct box* b) {
    owns b->p;
    consumes b->p[0..1];
    consumes allocation(b->p, 4);
    ensures b->p == old(b->p);
}

int32 f(struct box* b, int32 c) {
    owns b->p;
    ensures true;
} by {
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
