# x
```c filename=t.c
#include <string.h>
struct rc { char c; int x; };
void cp(struct rc *d, const struct rc *s) { memcpy(d, s, sizeof(*d)); }
void t8(unsigned char *q) { }
void f(unsigned char *o, struct rc *d, const struct rc *s) { cp(d, s); }
```
```click
verifying "t.c";
void cp(struct rc* d, const struct rc* s) { owns *d; views *s; }
void t8(uint8* q) { owns q[0..8]; }
void f(uint8* o, struct rc* d, const struct rc* s) { owns o[0..8]; views *s;  requires o == (d as (uint8*)); requires aligned(d, 4);  }
```
```expect
pass
```
