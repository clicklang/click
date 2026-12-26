# A loop returns a cell a call unwrote from the middle

After the loop the function may not say `p[2]` is written.

```c filename=a_loop_returns_a_cell_a_call_unwrote_from_the_middle.c
#include <string.h>
void g(unsigned char *p);
void h(unsigned char *p);
void s(unsigned char *p);
void f(unsigned char *p, int c, int d) { while (1) { h(p + 2); break; }  }
```

```click
verifying "a_loop_returns_a_cell_a_call_unwrote_from_the_middle.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
void f(uint8* p, int32 c, int32 d) { owns p[0..3]; } by { loop { decreases 0; owns p[2..3]; initialize by close(); maintain by { step(); step(); } }  step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
