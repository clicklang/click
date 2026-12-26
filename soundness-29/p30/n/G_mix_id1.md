# x
```c filename=t.c
#include <stdlib.h>
struct h { int *f; int *g; };
int *id(int *x) { return x; }
int *adv(int *x) { return x + 1; }
int *pick(int *x, int *y) { return y; }
int isnull(int *x) { return x == 0; }
int *mk(void);
int f(int *p, int *r, int n, int *q) { int *u = id(r); u = u + 1; free(p); return u == 0; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32* adv(int32* x) { requires viewable(memory(x[0..2])); views x[0..2]; ensures result == x + 1; }
int32* pick(int32* x, int32* y) { ensures result == y; }
int32 isnull(int32* x) { ensures 0 <= result; ensures result <= 1; }
extern int32* mk() { allocates(result, 12); produces result[0..3]; ensures result != 0; }
int32 f(int32* p, int32* r, int32 n, int32* q) { requires p - 1 == q; requires q + n == r; requires n == 1; consumes p[0..3]; consumes allocation(p, 12); requires p != 0; ensures 0 == 0; }
```
```expect
pass
```
