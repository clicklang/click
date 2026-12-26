# A kept fold is unchanged by a call that frees another block

`release` frees the block of `h`. The caller keeps `holding(g)` across the
call, so `g->d` and the block it points to stay usable.

```c filename=t.c
#include <stdlib.h>
struct holder { int *d; };
void release(struct holder *h) { free(h->d); }
int f(struct holder *h, struct holder *g) {
    release(h);
    return g->d == g->d;
}
```

```click
resource holding(h: struct holder*) {
    owns h->d;
    owns allocation(h->d, 4);
    owns h->d[0..1];
}

verifying "t.c";

void release(struct holder* h) {
    owns h->d;
    consumes h->d[0..1];
    consumes allocation(h->d, 4);
}
int32 f(struct holder* h, struct holder* g) {
    consumes holding(h);
    produces h->d;
    owns holding(g);
    ensures result == 1;
}
```

```expect
pass
```
