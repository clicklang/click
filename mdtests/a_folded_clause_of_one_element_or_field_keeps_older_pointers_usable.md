# A folded clause of one element or field keeps older pointers usable

A clause may own one element, a field of a nested struct or a member array. Each
pointer is used before its block is freed.

```c filename=t.c
#include <stdlib.h>
struct inner { int k; int *p; };
struct outer { int n; struct inner in; int *w[4]; };
void tick(void);
int element(int **a) {
    int *x = a[1];
    tick();
    int r = x == 0;
    free(a[1]);
    return r;
}
int nested(struct outer *a) {
    int *x = a->in.p;
    tick();
    int r = x == 0;
    free(a->in.p);
    return r;
}
int member(struct outer *a) {
    int *x = a->w[1];
    tick();
    int r = x == 0;
    free(a->w[1]);
    return r;
}
```

```click
verifying "t.c";

abstract resource token();

resource slot(a: int32**) {
    owns a[1];
    owns a[1][0..1];
    owns allocation(a[1], 4);
}

resource in_struct(a: struct outer*) {
    owns a->in.p;
    owns a->in.p[0..1];
    owns allocation(a->in.p, 4);
}

resource in_array(a: struct outer*) {
    owns a->w[0..4];
    owns a->w[1][0..1];
    owns allocation(a->w[1], 4);
}

extern void tick() {
    owns token();
}

int32 element(int32** a) {
    owns token();
    consumes slot(a);
    ensures 0 == 0;
} by {
    unfold(slot(a));
    step();
    step();
    fold(slot(a));
    step();
    unfold(slot(a));
    step_until(function.exit);
    close();
}

int32 nested(struct outer* a) {
    owns token();
    consumes in_struct(a);
    ensures 0 == 0;
} by {
    unfold(in_struct(a));
    step();
    step();
    fold(in_struct(a));
    step();
    unfold(in_struct(a));
    step_until(function.exit);
    close();
}

int32 member(struct outer* a) {
    owns token();
    consumes in_array(a);
    ensures 0 == 0;
} by {
    unfold(in_array(a));
    step();
    step();
    fold(in_array(a));
    step();
    unfold(in_array(a));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
