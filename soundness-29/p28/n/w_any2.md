# x
```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int f(int *p, int *r) { free(p); int *q = malloc(36); if (q == 0) { return 7; } int *z = q + 1; int *t = r; if (r == z) { t = z; } *z = 1; if (r == z) { *t = 7; } else { *z = 7; } int x = *z; free(q); return x; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32 f(int32* p, int32* r) { requires exists (k: int32) { 0 <= k and k < 3 and r == p + k }; consumes p[0..9]; consumes allocation(p, 36); ensures result == 7; }
```
```expect
pass
```
