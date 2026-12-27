# Arms that unwrite different cells leave both unwritten

Writing `p[0]` again leaves `p[2]`, which the other arm may not have written.

```c filename=arms_that_unwrite_different_cells_leave_both_unwritten.c
#include <string.h>
void g(unsigned char *p);
void h(unsigned char *p);
void s(unsigned char *p);
void f(unsigned char *p, int c, int d) { if (c) { h(p); } else { h(p + 2); } p[0] = 1; }
```

```click
verifying "arms_that_unwrite_different_cells_leave_both_unwritten.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
void f(uint8* p, int32 c, int32 d) { owns p[0..3]; } by { branch { true => { step();  } false => { step();  } } step(); step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
