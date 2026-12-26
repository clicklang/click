```c filename=a.c
#include <stdlib.h>
struct vec { int *data; int len; int cap; };
void take(int *p);
void f(struct vec *n, int *q, int *z, int *u0, int *u1, int *u2, int *u3, int *u4, int *u5, int *u6, int *u7, int *u8, int *u9, int *u10, int *u11, int *u12, int *u13, int *u14, int *u15, int *u16, int *u17, int *u18, int *u19, int *u20, int *u21, int *u22, int *u23, int *u24, int *u25, int *u26, int *u27, int *u28, int *u29, int *u30, int *u31) { { int i = 0; while (i < 3) { n->len = 1; i = i + 1; } } }
```

```click
import click::separation;
verifying "a.c";
resource R(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }
resource cell(p: int32*) { owns *p; }
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
extern void take(int32* p) { consumes blk(p); }
void f(struct vec* n, int32* q, int32* z, int32* u0, int32* u1, int32* u2, int32* u3, int32* u4, int32* u5, int32* u6, int32* u7, int32* u8, int32* u9, int32* u10, int32* u11, int32* u12, int32* u13, int32* u14, int32* u15, int32* u16, int32* u17, int32* u18, int32* u19, int32* u20, int32* u21, int32* u22, int32* u23, int32* u24, int32* u25, int32* u26, int32* u27, int32* u28, int32* u29, int32* u30, int32* u31) {
 owns l: R(n); owns *q; requires separate(l, memory(*u0)); requires separate(l, memory(*u1)); requires separate(l, memory(*u2)); requires separate(l, memory(*u3)); requires separate(l, memory(*u4)); requires separate(l, memory(*u5)); requires separate(l, memory(*u6)); requires separate(l, memory(*u7)); requires separate(l, memory(*u8)); requires separate(l, memory(*u9)); requires separate(l, memory(*u10)); requires separate(l, memory(*u11)); requires separate(l, memory(*u12)); requires separate(l, memory(*u13)); requires separate(l, memory(*u14)); requires separate(l, memory(*u15)); requires separate(l, memory(*u16)); requires separate(l, memory(*u17)); requires separate(l, memory(*u18)); requires separate(l, memory(*u19)); requires separate(l, memory(*u20)); requires separate(l, memory(*u21)); requires separate(l, memory(*u22)); requires separate(l, memory(*u23)); requires separate(l, memory(*u24)); requires separate(l, memory(*u25)); requires separate(l, memory(*u26)); requires separate(l, memory(*u27)); requires separate(l, memory(*u28)); requires separate(l, memory(*u29)); requires separate(l, memory(*u30)); requires separate(l, memory(*u31)); requires separate(l, memory(*z)); ensures separate(l, memory(*z));
} by { step_until(loop(0).entry); loop { invariant 0 <= i; invariant i <= 3; invariant separate(l, memory(*z)); invariant separate(l, memory(*u0)); invariant separate(l, memory(*u1)); invariant separate(l, memory(*u2)); invariant separate(l, memory(*u3)); invariant separate(l, memory(*u4)); invariant separate(l, memory(*u5)); invariant separate(l, memory(*u6)); invariant separate(l, memory(*u7)); invariant separate(l, memory(*u8)); invariant separate(l, memory(*u9)); invariant separate(l, memory(*u10)); invariant separate(l, memory(*u11)); invariant separate(l, memory(*u12)); invariant separate(l, memory(*u13)); invariant separate(l, memory(*u14)); invariant separate(l, memory(*u15)); invariant separate(l, memory(*u16)); invariant separate(l, memory(*u17)); invariant separate(l, memory(*u18)); invariant separate(l, memory(*u19)); invariant separate(l, memory(*u20)); invariant separate(l, memory(*u21)); invariant separate(l, memory(*u22)); invariant separate(l, memory(*u23)); invariant separate(l, memory(*u24)); invariant separate(l, memory(*u25)); invariant separate(l, memory(*u26)); invariant separate(l, memory(*u27)); invariant separate(l, memory(*u28)); invariant separate(l, memory(*u29)); invariant separate(l, memory(*u30)); invariant separate(l, memory(*u31)); decreases 3 - i; owns l: R(n); owns *q; maintain by { unfold(l); step(); fold(l); step(); close(); } } step_until(function.exit); close(); }
```

```expect
pass
```
