# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
void tc(int *b);
int h(int *b, int *p) { tc(b); int x = *b; free(p); int y = *b; return y - x; }
```
```click
verifying "t.c";
extern void tc(int32* b) { owns b[0..1]; }
int32 h(int32* b, int32* p) { owns b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == 0; }
```
```expect
pass
```
