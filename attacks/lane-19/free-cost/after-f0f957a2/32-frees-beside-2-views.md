```c filename=a.c
#include <stdlib.h>
struct nd { int *d; int *e; int v; };
struct pr { struct nd *l; struct nd *r; };
void f(int *b0, int *b1, int *b2, int *b3, int *b4, int *b5, int *b6, int *b7, int *b8, int *b9, int *b10, int *b11, int *b12, int *b13, int *b14, int *b15, int *b16, int *b17, int *b18, int *b19, int *b20, int *b21, int *b22, int *b23, int *b24, int *b25, int *b26, int *b27, int *b28, int *b29, int *b30, int *b31, struct nd *n0, struct nd *n1) { free(b0); free(b1); free(b2); free(b3); free(b4); free(b5); free(b6); free(b7); free(b8); free(b9); free(b10); free(b11); free(b12); free(b13); free(b14); free(b15); free(b16); free(b17); free(b18); free(b19); free(b20); free(b21); free(b22); free(b23); free(b24); free(b25); free(b26); free(b27); free(b28); free(b29); free(b30); free(b31); }
```

```click
verifying "a.c";
resource cell(p: int32*) { owns *p; }
resource nd(n: struct nd*) { owns *n; owns n->d[0..1]; owns n->e[0..1]; }
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource deep(p: struct pr*) { owns *p; owns nd(p->l); owns nd(p->r); }
resource vw(p: int32*, q: int32*) { owns *p; views *q; }
void f(int32* b0, int32* b1, int32* b2, int32* b3, int32* b4, int32* b5, int32* b6, int32* b7, int32* b8, int32* b9, int32* b10, int32* b11, int32* b12, int32* b13, int32* b14, int32* b15, int32* b16, int32* b17, int32* b18, int32* b19, int32* b20, int32* b21, int32* b22, int32* b23, int32* b24, int32* b25, int32* b26, int32* b27, int32* b28, int32* b29, int32* b30, int32* b31, struct nd* n0, struct nd* n1) { consumes allocation(b0, 4); consumes b0[0..1]; consumes allocation(b1, 4); consumes b1[0..1]; consumes allocation(b2, 4); consumes b2[0..1]; consumes allocation(b3, 4); consumes b3[0..1]; consumes allocation(b4, 4); consumes b4[0..1]; consumes allocation(b5, 4); consumes b5[0..1]; consumes allocation(b6, 4); consumes b6[0..1]; consumes allocation(b7, 4); consumes b7[0..1]; consumes allocation(b8, 4); consumes b8[0..1]; consumes allocation(b9, 4); consumes b9[0..1]; consumes allocation(b10, 4); consumes b10[0..1]; consumes allocation(b11, 4); consumes b11[0..1]; consumes allocation(b12, 4); consumes b12[0..1]; consumes allocation(b13, 4); consumes b13[0..1]; consumes allocation(b14, 4); consumes b14[0..1]; consumes allocation(b15, 4); consumes b15[0..1]; consumes allocation(b16, 4); consumes b16[0..1]; consumes allocation(b17, 4); consumes b17[0..1]; consumes allocation(b18, 4); consumes b18[0..1]; consumes allocation(b19, 4); consumes b19[0..1]; consumes allocation(b20, 4); consumes b20[0..1]; consumes allocation(b21, 4); consumes b21[0..1]; consumes allocation(b22, 4); consumes b22[0..1]; consumes allocation(b23, 4); consumes b23[0..1]; consumes allocation(b24, 4); consumes b24[0..1]; consumes allocation(b25, 4); consumes b25[0..1]; consumes allocation(b26, 4); consumes b26[0..1]; consumes allocation(b27, 4); consumes b27[0..1]; consumes allocation(b28, 4); consumes b28[0..1]; consumes allocation(b29, 4); consumes b29[0..1]; consumes allocation(b30, 4); consumes b30[0..1]; consumes allocation(b31, 4); consumes b31[0..1]; views *n0; views *n1; } by {   step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step();   step_until(function.exit); close(); }
```

```expect
pass
```
