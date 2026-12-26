# x
```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int f(int *p, int *r, int *q) { free(p); return r == 0; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32 f(int32* p, int32* r, int32* q) { requires r == q + 1; requires q == p + 1; consumes p[0..9]; consumes allocation(p, 36); ensures 0 <= result; }
```
```expect
pass
```
