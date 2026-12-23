# A call's write through an allocated struct's field is read back

The true claim for
[the refused one](a_call_writes_a_local_through_an_allocated_structs_field.md):
`set` writes 2 to `x`.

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
    ensures result == 2;
}
```

```expect
pass
```
