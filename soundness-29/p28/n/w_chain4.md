# x
```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int f(int *p, int *r, int *a, int *b, int *c) { free(p); int *q = malloc(36); if (q == 0) { return 7; } int *z = q + 4; int *t = r; if (r == z) { t = z; } *z = 1; if (r == z) { *t = 7; } else { *z = 7; } int x = *z; free(q); return x; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32 f(int32* p, int32* r, int32* a, int32* b, int32* c) { requires a == p + 1; requires b == a + 1; requires c == b + 1; requires r == c + 1; consumes p[0..9]; consumes allocation(p, 36); ensures result == 7; }
```
```expect
pass
```
