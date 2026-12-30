# A loop may not leave one of two moving elements unwritten

Each pass hands `p[i..i + 2]` over, gets it back unwritten, and writes only `p[i]`. So `p[3]` is
unwritten after the last pass.

```c filename=a_loop_may_not_leave_one_of_two_moving_elements_unwritten.c
#include <string.h>
void take(unsigned char *p, int n);
int f(unsigned char *p) { int i = 0; while (i < 3) { take(p + i, 2); p[i] = 1; i = i + 1; } return p[3]; }
```

```click
verifying "a_loop_may_not_leave_one_of_two_moving_elements_unwritten.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
int32 f(uint8* p) { owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
```

```expect
fail: loop state join changes heap allocation lifetime; the body path does not reach the loop-head state
```
