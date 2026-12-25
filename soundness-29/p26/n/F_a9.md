# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d, const struct rc *s) { memcpy(d, s, sizeof(*d)); }
void t8(unsigned char *q) { }
void t4(unsigned char *q) { }
int f(unsigned char *o, struct rc *d, const struct rc *s, int n) { d->c = 1; d->x = 1; *d = *s; t8(o); return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
void cp(struct rc* d, const struct rc* s) { owns *d; views *s; }
void t8(uint8* q) { owns q[0..8]; }
void t4(uint8* q) { owns q[0..4]; }
int32 f(uint8* o, struct rc* d, const struct rc* s, int32 n) { consumes o[0..8];  views *s; requires o == (d as (uint8*)); requires aligned(d, 4); requires 0 <= n; ensures 0 == 0; }
```
```expect
pass
```
