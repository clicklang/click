# A new block is compared with a pointer that any held or viewed resource shows live

Viewing a folded resource that owns the object unless the pointer is null shows
as much as owning it, and a second resource about the same pointer takes nothing
away. Owning the allocation shows that nothing has freed it, as does a resource
that owns it, held at least once.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int viewed(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    if ((uintptr_t)q == (uintptr_t)n) {
        r = 1;
    }
    free(n);
    return r;
}
int twice(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    if ((uintptr_t)q == (uintptr_t)n) {
        r = 1;
    }
    free(n);
    return r;
}
int allocated(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    if ((uintptr_t)q == (uintptr_t)n) {
        r = 1;
    }
    free(n);
    return r;
}
int nested(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    if ((uintptr_t)q == (uintptr_t)n) {
        r = 1;
    }
    free(n);
    return r;
}
int counted(int *q, int k) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    if ((uintptr_t)q == (uintptr_t)n) {
        r = 1;
    }
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource maybe(q: int32*) { if q != 0 { owns q[0..1]; } }
resource tag(q: int32*) { fact q == q; }
resource block(q: int32*) { owns allocation(q, 4); }

int32 viewed(int32* q) {
    views maybe(q);
    ensures result == 0 or result == 1;
}

int32 twice(int32* q) {
    owns maybe(q);
    owns tag(q);
    ensures result == 0 or result == 1;
}

int32 allocated(int32* q) {
    owns allocation(q, 4);
    ensures result == 0 or result == 1;
}

int32 nested(int32* q) {
    owns block(q);
    ensures result == 0 or result == 1;
}

int32 counted(int32* q, int32 k) {
    requires k > 0;
    owns k of block(q);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
