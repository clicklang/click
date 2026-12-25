# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
int h(int *b, int *p) { *b = 7; free(p); int y = *b; return y; }
```
```click
verifying "t.c";
int32 h(int32* b, int32* p) { owns b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == 7; } by { step(); step(); step(); step(); have y == at(statement(0).exit, *b) by { close(); } step(); close(); }
```
```expect
pass
```
