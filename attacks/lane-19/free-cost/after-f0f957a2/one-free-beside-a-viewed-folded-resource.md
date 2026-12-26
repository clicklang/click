```c filename=a.c
#include <stdlib.h>
struct nd { int *d; int *e; int v; };
struct pr { struct nd *l; struct nd *r; };
void f(int *b0, struct nd *n0) { free(b0); }
```

```click
verifying "a.c";
resource cell(p: int32*) { owns *p; }
resource nd(n: struct nd*) { owns *n; owns n->d[0..1]; owns n->e[0..1]; }
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource deep(p: struct pr*) { owns *p; owns nd(p->l); owns nd(p->r); }
resource vw(p: int32*, q: int32*) { owns *p; views *q; }
void f(int32* b0, struct nd* n0) { consumes allocation(b0, 4); consumes b0[0..1]; views nd(n0); } by {  step();  step_until(function.exit); close(); }
```

```expect
pass
```
