# x
```c filename=t.c
int df(int a, int b);
#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d, const struct rc *s) { memcpy(d, s, sizeof(*d)); }
void t8(unsigned char *q) { }
void f(unsigned char *o, struct rc *d, const struct rc *s) { cp(d, s); }
int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; p[0] = 0; p[1] = 0; p[2] = 0; p[3] = 0; p[4] = 0; p[5] = 0; p[6] = 0; p[7] = 0; b.c = 1; b.x = 2; f(p, &a, &b); int y = p[1]; int q = y + 5; int r = df(y + 5, q); return r; }
```
```click
verifying "t.c";
extern int32 df(int32 a, int32 b) { ensures (a == b) implies result == 0; }
void cp(struct rc* d, const struct rc* s) { owns *d; views *s; }
void t8(uint8* q) { owns q[0..8]; }
void f(uint8* o, struct rc* d, const struct rc* s) { owns o[0..8]; views *s; requires o == (d as (uint8*)); requires aligned(d, 4); }
int32 top() { ensures result == 0; }
```
```expect
pass
```
