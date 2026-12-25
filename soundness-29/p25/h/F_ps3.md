# x
```c filename=t.c
#include <stdlib.h>
struct nd { int v; };
struct nd *ps(struct nd *p);
int h(struct nd *p, int *a) { free(a); int x = p->v; struct nd *q = ps(p); int y = q->v; free(q); if (x == y) { return 1; } return 0; }
```
```click
verifying "t.c";
resource node(q: struct nd*) { owns q->v; owns allocation(q, 4); }
extern struct nd* ps(struct nd* p) { consumes p->v; consumes allocation(p, 4); produces result->v; produces allocation(result, 4); ensures result == p; }
int32 h(struct nd* p, int32* a) { consumes p->v; consumes allocation(p, 4); consumes a[0..1]; consumes allocation(a, 4); ensures result == 1; }
```
```expect
pass
```
