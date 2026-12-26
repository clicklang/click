# x
```c filename=t.c
#include <stdlib.h>
int *id(int *x) { return x; }
int *adv(int *x) { return x + 1; }
int f(int *p, int *q0, int *q1, int *q2, int *q3, int *q4, int *q5) { free(p); return q5 == 0; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32* adv(int32* x) { views x[0..2]; ensures result == x + 1; }
int32 f(int32* p, int32* q0, int32* q1, int32* q2, int32* q3, int32* q4, int32* q5) { requires q0 == p + 1; requires q1 == q0 + 1; requires q2 == q1 + 1; requires q3 == q2 + 1; requires q4 == q3 + 1; requires q5 == q4 + 1; consumes p[0..9]; consumes allocation(p, 36); ensures 0 <= result; }
```
```expect
pass
```
