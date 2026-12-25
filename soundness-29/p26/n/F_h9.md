# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
#include <stdlib.h>
#include <string.h>
int f(int c) { unsigned char *p = malloc(4); if (p == 0) { return 0; } memset(p, 0, 4); free(p); unsigned char *q = malloc(4); if (q == 0) { return 0; } int r = q[0]; free(q); return r; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(int32 c) {  ensures 0 == 0; }
```
```expect
pass
```
