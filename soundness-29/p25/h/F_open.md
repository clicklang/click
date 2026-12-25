# x
```c filename=t.c
#include <stdlib.h>
struct nd { int v; };
struct nd *mk(void);
int h(struct nd *p) { int x = p->v; free(p); struct nd *q = mk(); int y = q->v; free(q); if (x == y) { return 1; } return 0; }
```
```click
verifying "t.c";
resource node(q: struct nd*) { owns q->v; owns allocation(q, 4); }
extern struct nd* mk() { produces result->v; produces allocation(result, 4); }
int32 h(struct nd* p) { consumes p->v; consumes allocation(p, 4); ensures result == 1; }
```
```expect
pass
```
