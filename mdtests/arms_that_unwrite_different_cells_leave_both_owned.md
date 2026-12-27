# Arms that unwrite different cells leave both owned

After the branch the function writes both cells again.

```c filename=arms_that_unwrite_different_cells_leave_both_owned.c
#include <string.h>
void g(unsigned char *p);
void h(unsigned char *p);
void s(unsigned char *p);
void f(unsigned char *p, int c, int d) { if (c) { h(p); } else { h(p + 2); } p[0] = 1; p[2] = 1; }
```

```click
verifying "arms_that_unwrite_different_cells_leave_both_owned.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
void f(uint8* p, int32 c, int32 d) { owns p[0..3]; } by { branch { true => { step();  } false => { step();  } } step(); step();  step_until(function.exit); close(); }
```

```expect
pass
```
