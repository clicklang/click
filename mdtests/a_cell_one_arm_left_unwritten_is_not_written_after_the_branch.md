# A cell one arm left unwritten is not written after the branch

The function owns `p[0]` and may not say it is written.

```c filename=a_cell_one_arm_left_unwritten_is_not_written_after_the_branch.c
#include <string.h>
void g(unsigned char *p);
void h(unsigned char *p);
void s(unsigned char *p);
void f(unsigned char *p, int c, int d) { if (c) { h(p); } }
```

```click
verifying "a_cell_one_arm_left_unwritten_is_not_written_after_the_branch.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
extern void s(uint8* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
void f(uint8* p, int32 c, int32 d) { owns p[0..3]; } by { branch { true => { step();  } false => {  } }  step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
