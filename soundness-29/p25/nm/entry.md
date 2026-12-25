# x
```c filename=t.c
#include <stdlib.h>
struct bx { int *p; };
int h(int *b, int *p) { free(p); int y = *b; return y; }
```
```click
verifying "t.c";
int32 h(int32* b, int32* p) { views b[0..1]; consumes p[0..1]; consumes allocation(p, 4); ensures result == old(*b); } by { step(); step(); step(); have at(statement(1).exit, *b) == at(function.entry, *b) by { close(); } step(); close(); }
```
```expect
pass
```
