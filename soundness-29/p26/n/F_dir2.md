# x
```c filename=t.c
#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d, const struct rc *s) { memcpy(d, s, sizeof(*d)); }
void t8(unsigned char *q) { }
int top(void) { struct rc a; struct rc b; unsigned char *p = (unsigned char *)(void *)&a; p[0] = 0; p[1] = 0; p[2] = 0; p[3] = 0; p[4] = 0; p[5] = 0; p[6] = 0; p[7] = 0; b.c = 1; b.x = 2; cp(&a, &b); t8(p); int y = p[1]; int r = 0; if (y == 3) { r = r + 1; } if (y != 3) { r = r + 1; } return r; }
```
```click
verifying "t.c";
void cp(struct rc* d, const struct rc* s) { owns *d; views *s; }
void t8(uint8* q) { owns q[0..8]; }
int32 top() { ensures result == 1; }
```
```expect
pass
```
