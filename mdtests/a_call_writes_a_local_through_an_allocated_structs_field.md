# A call writes a local through an allocated struct's field

`mk` returns a new struct whose field `p` holds the address of `x`, and `set`
writes 2 through that field, so `x` no longer holds 1.

```c filename=allocated_struct_call_write.c
#include <stdlib.h>

struct h { int *p; int n; };

struct h *mk(int *p);
void drop(struct h *h) { free(h); }
void set(struct h *h) { *h->p = h->n; }

int f(void) {
    int x = 1;
    struct h *h = mk(&x);
    set(h);
    drop(h);
    return x;
}
```

```click
verifying "allocated_struct_call_write.c";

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

void set(struct h *h) {
    views h[0..1];
    owns h->p[0..1];
    ensures *h->p == h->n;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: `x` may have changed since earlier in this function
```
