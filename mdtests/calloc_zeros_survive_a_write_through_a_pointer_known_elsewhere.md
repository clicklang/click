# `calloc`'s zeros survive a write through a returned pointer known to be elsewhere

`q` is a pointer a call returned, so its spelling alone could name any
storage. `id` promises `q == a`, and `a` is the caller's own object, so the
write through `q` leaves the new allocation zero. The same holds for a
returned pointer to a local or to another live allocation.

```c filename=elsewhere.c
#include <stdlib.h>
int *id(int *p) { return p; }
void set(int *q) { *q = 5; }
int argument(int *a) {
    int *p = calloc(4, 4);
    if (!p) return 0;
    int *q = id(a);
    set(q);
    int r = p[1];
    free(p);
    return r;
}
int local(void) {
    int x = 1;
    int *p = calloc(4, 4);
    if (!p) return 0;
    int *q = id(&x);
    set(q);
    int r = p[1];
    free(p);
    return r;
}
int two_blocks(void) {
    int *p = calloc(4, 4);
    if (p == 0) return 0;
    int *q = calloc(4, 4);
    if (q == 0) { free(p); return 0; }
    set(id(q));
    int r = p[0];
    free(p);
    free(q);
    return r;
}
```

```click
verifying "elsewhere.c";
int32* id(int32* p) { ensures result == p; }
void set(int32* q) { owns *q; ensures *q == 5; }
int32 argument(int32* a) { owns *a; ensures result == 0; }
int32 local() { ensures result == 0; }
int32 two_blocks() { ensures result == 0; }
```

```expect
pass
```
