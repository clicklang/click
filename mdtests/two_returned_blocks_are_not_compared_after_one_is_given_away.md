# Two returned blocks are not compared after one is given away

`give` may free `held` and allocate again, so `take` may return its address.
Both came from calls, but `held` is no longer shown to point to a live object.

```c filename=t.c
#include <stdlib.h>
struct pool { int *slot; };
void give(struct pool *a, int *p);
int *take(struct pool *a);
int *mk(void);
int f(struct pool *a) { int *held = mk(); give(a, held); int *p = take(a); int d = held == p; free(p); return d; }
```

```click
verifying "t.c";

resource full(a: struct pool*) {
    owns a->slot;
    owns allocation(a->slot, 4);
    owns a->slot[0..1];
}
extern int32* mk() { produces allocation(result, 4); produces result[0..1]; ensures result != 0; }
extern int32* take(struct pool* a) { consumes full(a); produces a->slot; produces allocation(result, 4); produces result[0..1]; ensures result != 0; }
extern void give(struct pool* a, int32* p) { consumes a->slot; consumes allocation(p, 4); consumes p[0..1]; produces full(a); }
int32 f(struct pool* a) { owns a->slot; ensures 0 == 0; }
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
