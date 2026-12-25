# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
struct bx *mk(struct bx *p, int *a);
int h(struct bx *p, int *a) { int *x = p->p; struct bx *q = mk(p, a); int *y = q->p; free(q); if (x == y) { return 1; } return 0; }
```
```click
verifying "t.c";
resource nd(q: struct bx*) { owns q->p; owns allocation(q, 8); }
resource nd2(q: struct bx*) { owns nd(q); }
extern struct bx* mk(struct bx* p, int32* a) { consumes nd2(p); produces nd2(result); ensures result == p; consumes a[0..1]; consumes allocation(a, 4); }
int32 h(struct bx* p, int32* a) { consumes p->p; consumes allocation(p, 8); consumes a[0..1]; consumes allocation(a, 4); ensures result == 1; } by { step(); step(); fold(nd(p)); fold(nd2(p)); step(); step(); step(); unfold(nd2(q)); unfold(nd(q)); step_until(function.exit); close(); }
```
```expect
pass
```
