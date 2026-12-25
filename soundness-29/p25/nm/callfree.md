# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
int *rn(int *p);
int h(int *b, int *p) { int x = *b; int *q = rn(p); int y = *b; free(q); return y - x; }
```
```click
verifying "t.c";
extern int32* rn(int32* p) { consumes p[0..1]; consumes allocation(p, 4); produces result[0..1]; produces allocation(result, 4); }
int32 h(int32* b, int32* p) { views b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == 0; }
```
```expect
pass
```
