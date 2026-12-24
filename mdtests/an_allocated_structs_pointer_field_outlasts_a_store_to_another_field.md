# An allocated struct's pointer field outlasts a store to another field

`mk` returns a new struct whose field `p` holds the address of `x`. The store to
`h->n` leaves it alone, and the store through `h->p` makes `f` return 2.

```c filename=allocated_struct_other_field.c
#include <stdlib.h>

struct h { int *p; int n; };

struct h *mk(int *p);
void drop(struct h *h) { free(h); }

int f(void) {
    int x = 1;
    struct h *h = mk(&x);
    h->n = 4;
    *h->p = 2;
    drop(h);
    return x;
}
```

```click
verifying "allocated_struct_other_field.c";

extern struct h *mk(int32* p) {
    allocates(result, 16);
    produces result[0..1];
    ensures result != 0;
    ensures result->p == p;
    ensures result->n == 2;
}

void drop(struct h *h) {
    consumes allocation(h, 16);
    consumes h[0..1];
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 2, right side evaluated to 1
```
