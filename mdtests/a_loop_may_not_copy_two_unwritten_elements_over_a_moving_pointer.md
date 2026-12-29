# A loop may not copy two unwritten elements over a moving pointer

`q` may be unwritten, and copying it leaves `p[i..i + 2]` as unwritten as `q[i..i + 2]`.

```c filename=a_loop_may_not_copy_two_unwritten_elements_over_a_moving_pointer.c
#include <string.h>
int f(unsigned char *p, const unsigned char *q) { int i = 0; while (i < 3) { memcpy(p + i, q + i, 2); i = i + 1; } return p[0]; }
```

```click
verifying "a_loop_may_not_copy_two_unwritten_elements_over_a_moving_pointer.c";
int32 f(uint8* p, const uint8* q) { owns p[0..12]; views uninitialized(q[0..12]); } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
```

```expect
fail: representation copy with a possibly uninitialized source needs an exact raw output
```
