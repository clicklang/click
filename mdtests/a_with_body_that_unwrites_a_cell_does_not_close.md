# A with body that unwrites a cell does not close

`buf4(p)` promises written bytes, and `h` may leave `p[0]` unwritten.

```c filename=a_with_body_that_unwrites_a_cell_does_not_close.c
#include <string.h>
void h(unsigned char *p);
void s(unsigned char *p);
int rd(const unsigned char *p);
void r4(const unsigned char *p);
void hb(unsigned char *p);
void f(unsigned char *p) { h(p); }
```

```click
verifying "a_with_body_that_unwrites_a_cell_does_not_close.c";
resource buf4(p: uint8*) { owns p[0..4]; }
resource out(p: uint8*) { owns buf4(p); }
resource two(p: uint8*) { owns p[0..2]; owns p[2..4]; }
resource un4(p: uint8*) { owns uninitialized(p[0..4]); }
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
extern void r4(const uint8* p) { views buf4(p); ensures 0 == 0; }
void f(uint8* p) { owns buf4(p); ensures 0 == 0; } by { with (buf4(p)) { step(); }  step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
