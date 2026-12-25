# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
struct bx *mk(void);
int h(struct bx *p) { int *x = p->p; free(p); struct bx *q = mk(); int *y = q->p; free(q); if (x == y) { return 1; } return 0; }
```
```click
verifying "t.c";
resource nd(q: struct bx*) { owns q->p; owns allocation(q, 8); }
resource nd2(q: struct bx*) { owns nd(q); }
extern struct bx* mk() { produces nd2(result); }
int32 h(struct bx* p) { consumes p->p; consumes allocation(p, 8); ensures 0 == 0; } by { step(); step(); step(); step(); step(); step(); unfold(nd2(q)); unfold(nd(q)); step_until(function.exit); close(); }
```
```expect
pass
```
