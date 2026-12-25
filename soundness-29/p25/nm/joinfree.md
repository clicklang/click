# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
int h(int *b, int *p, int c) { int x = *b; if (c) { free(p); } else { *p = 1; free(p); } int y = *b; return y - x; }
```
```click
verifying "t.c";
int32 h(int32* b, int32* p, int32 c) { views b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == 0; }
```
```expect
pass
```
