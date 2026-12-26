```c filename=a.c
#include <stdlib.h>
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *b0, int *b1, int *b2, int *b3, int *b4, int *b5, int *b6, int *b7, int *b8, int *b9, int *b10, int *b11, int *b12, int *b13, int *b14, int *b15) { free(b0); free(b1); free(b2); free(b3); free(b4); free(b5); free(b6); free(b7); free(b8); free(b9); free(b10); free(b11); free(b12); free(b13); free(b14); free(b15); }
```

```click
verifying "a.c";
resource R(p: struct vec*) { field cap: int32; owns *p; }
resource PR(p: struct vec*) { owns *p; owns p->data[0..4]; }
resource cell(p: int32*) { owns *p; }
resource ncell(p: int32*) { field v: int32; owns *p; }
void f(struct vec* n, int32* b0, int32* b1, int32* b2, int32* b3, int32* b4, int32* b5, int32* b6, int32* b7, int32* b8, int32* b9, int32* b10, int32* b11, int32* b12, int32* b13, int32* b14, int32* b15) {
 owns l: R(n); consumes allocation(b0, 4); consumes b0[0..1]; consumes allocation(b1, 4); consumes b1[0..1]; consumes allocation(b2, 4); consumes b2[0..1]; consumes allocation(b3, 4); consumes b3[0..1]; consumes allocation(b4, 4); consumes b4[0..1]; consumes allocation(b5, 4); consumes b5[0..1]; consumes allocation(b6, 4); consumes b6[0..1]; consumes allocation(b7, 4); consumes b7[0..1]; consumes allocation(b8, 4); consumes b8[0..1]; consumes allocation(b9, 4); consumes b9[0..1]; consumes allocation(b10, 4); consumes b10[0..1]; consumes allocation(b11, 4); consumes b11[0..1]; consumes allocation(b12, 4); consumes b12[0..1]; consumes allocation(b13, 4); consumes b13[0..1]; consumes allocation(b14, 4); consumes b14[0..1]; consumes allocation(b15, 4); consumes b15[0..1];
 
} by { unfold(l); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); fold(l); step_until(function.exit); close(); }
```

```expect
pass
```
