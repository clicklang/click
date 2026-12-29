# A block can be freed beside a box that was lent

The box owns every byte it shows, so none of them is in the block at `r`.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int look(struct box *b);
int f(struct box *b, int *r) {
    int u = look(b);
    free(r);
    return u;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern int32 look(struct box* b) { owns held_box(b); }

int32 f(struct box* b, int32* r) {
    owns held_box(b);
    requires r != 0;
    requires aligned(r, 4);
    consumes r[0..1];
    consumes allocation(r, 4);
    ensures 0 == 0;
}
```

```expect
pass
```
