# A loop works on two elements at a moving pointer

Each pass hands `p[i..i + 2]` to a call and gets it back written. The range is then held in
three pieces, one of them under the name `p + i`. They still show every byte of `p[0..12]`
written, so the next pass and the code after the loop read it.

```c filename=a_loop_works_on_two_elements_at_a_moving_pointer.c
#include <string.h>
void lend(unsigned char *p, int n);
int look(const unsigned char *p, int n);
int copies(unsigned char *p, const unsigned char *q) { int i = 0; while (i < 3) { memcpy(p + i, q + i, 2); i = i + 1; } return p[0]; }
int sets(unsigned char *p) { int i = 0; while (i < 3) { memset(p + i, 0, 2); i = i + 1; } return p[4]; }
int lends(unsigned char *p, int n) { int i = 0; while (i < 3) { lend(p + n, 2); i = i + 1; } return p[n]; }
int looks(unsigned char *p) { int i = 0; while (i < 3) { look(p + i, 2); i = i + 1; } return p[0]; }
```

```click
verifying "a_loop_works_on_two_elements_at_a_moving_pointer.c";
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns p[0..n]; }
extern int32 look(const uint8* p, int32 n) { requires 0 <= n; views p[0..n]; }
int32 copies(uint8* p, const uint8* q) { owns p[0..12]; views q[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
int32 sets(uint8* p) { owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; owns p[0..12]; } step_until(function.exit); close(); }
int32 lends(uint8* p, int32 n) { requires 0 <= n and n <= 10; owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
int32 looks(uint8* p) { owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
```

```expect
pass
```
