# x
```c filename=t.c
#include <stdlib.h>
struct nd { int v; };
void tc(struct nd *p, int *a) { free(a); p->v = 5; }
int h(struct nd *p, int *a) { int x = p->v; tc(p, a); int y = p->v; if (x == y) { return 1; } return 0; }
```
```click
verifying "t.c";
resource node(q: struct nd*) { owns q->v; owns allocation(q, 4); }
void tc(struct nd* p, int32* a) { owns p->v; consumes a[0..1]; consumes allocation(a, 4); ensures p->v == 5; }
int32 h(struct nd* p, int32* a) { owns p->v; consumes a[0..1]; consumes allocation(a, 4); ensures result == 1; }
```
```expect
pass
```
