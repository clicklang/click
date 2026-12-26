# x
```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int *adv(int *x) { return x + 1; }
int f(int *p, int *r) { int *u = id(r) + 1; free(p); return u == 0; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32* adv(int32* x) { views x[0..2]; ensures result == x + 1; }
int32 f(int32* p, int32* r) { views r[0..2]; requires p == r + 2; consumes p[0..9]; consumes allocation(p, 36); ensures 0 <= result; }
```
```expect
pass
```
