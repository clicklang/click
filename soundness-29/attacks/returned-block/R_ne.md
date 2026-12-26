# x
```c filename=t.c
#include <stdlib.h>
struct hd { int *d; int v; };
int *nw(int *x);
int f(struct hd *h, int *p, int *q) { int *n = nw(p); int *t = q; if (q == n) t = n; *n = 1; if (q == n) *t = 7; else *n = 7; int x = *n; free(n); return x; }
```
```click
resource one(p: int32*) { owns p[0..1]; owns allocation(p, 4); }
resource bx(h: struct hd*) { owns h->d; owns h->d[0..1]; owns allocation(h->d, 4); }
resource all(h: struct hd*) { owns *h; owns allocation(h, sizeof(struct hd)); owns h->d[0..1]; owns allocation(h->d, 4); }
verifying "t.c";
extern int32* nw(int32* x) { consumes x[0..1]; consumes allocation(x, 4); produces result[0..1]; produces allocation(result, 4); ensures result != x; }
int32 f(struct hd* h, int32* p, int32* q) { consumes p[0..1]; consumes allocation(p, 4); requires q == p; ensures result == 7; }
```
```expect
pass
```
