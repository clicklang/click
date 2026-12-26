# x
```c filename=t.c
#include <stdlib.h>
struct h { int *f; int *g; };
int *id(int *x) { return x; }
int *adv(int *x) { return x + 1; }
int *pick(int *x, int *y) { return y; }
int isnull(int *x) { return x == 0; }
int *mk(void);
int f(int *b, int k, int j, int *r) { free(b + k); return r == 0; }
```
```click
verifying "t.c";
int32* id(int32* x) { ensures result == x; }
int32* adv(int32* x) { requires viewable(memory(x[0..2])); views x[0..2]; ensures result == x + 1; }
int32* pick(int32* x, int32* y) { ensures result == y; }
int32 isnull(int32* x) { ensures 0 <= result; ensures result <= 1; }
extern int32* mk() { allocates(result, 12); produces result[0..3]; ensures result != 0; }
int32 f(int32* b, int32 k, int32 j, int32* r) { requires 0 <= k and k < 9; requires r == b + k + j; requires 3 <= j and j < 5; consumes (b + k)[0..3]; consumes allocation(b + k, 12); requires b + k != 0; ensures 0 == 0; }
```
```expect
pass
```
