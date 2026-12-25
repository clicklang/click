# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
int h(int *b, int *p, int c) { if (c) { *b = 3; } else { *b = 4; } int x = *b; free(p); int y = *b; return y - x; }
```
```click
verifying "t.c";
int32 h(int32* b, int32* p, int32 c) { owns b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == 0; }
```
```expect
pass
```
