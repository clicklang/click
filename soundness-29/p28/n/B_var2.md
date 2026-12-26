# x
```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int f(int *p, int *r, int i, int j) { free(p); return r == 0; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32 f(int32* p, int32* r, int32 i, int32 j) { requires r == p + i + j; requires i == 1; requires j == 1; consumes p[0..3]; consumes allocation(p, 12); ensures 0 <= result; }
```
```expect
pass
```
