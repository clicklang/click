# A memset in a with body does not outlast a call that unwrites

`memset` writes all four bytes, and `h` may then leave `p[0]` unwritten.

```c filename=a_memset_in_a_with_body_does_not_outlast_a_call_that_unwrites.c
#include <string.h>
void h(unsigned char *p);
void s(unsigned char *p);
int rd(const unsigned char *p);
void r4(const unsigned char *p);
void hb(unsigned char *p);
void f(unsigned char *p) { memset(p, 0, 4); h(p); rd(p); }
```

```click
verifying "a_memset_in_a_with_body_does_not_outlast_a_call_that_unwrites.c";
resource buf4(p: uint8*) { owns p[0..4]; }
resource out(p: uint8*) { owns buf4(p); }
resource two(p: uint8*) { owns p[0..2]; owns p[2..4]; }
resource un4(p: uint8*) { owns uninitialized(p[0..4]); }
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; ensures 0 == 0; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
extern void r4(const uint8* p) { views buf4(p); ensures 0 == 0; }
void f(uint8* p) { owns buf4(p); ensures 0 == 0; } by { with (buf4(p)) { step(); step(); step(); }  step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
