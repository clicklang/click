# A loan through an equal pointer writes nothing

`p[7]` was unwritten before the call.

```c filename=a_loan_through_an_equal_pointer_writes_nothing.c
#include <string.h>
void take(unsigned char *p, int n);
void lend(unsigned char *p, int n);
int f(unsigned char *p, unsigned char *q, int s) {
    lend(q + 7, 1);
    return p[7];
}
```

```click
verifying "a_loan_through_an_equal_pointer_writes_nothing.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
int32 f(uint8* p, uint8* q, int32 s) {
    requires q == p;
    consumes p[0..7];
    consumes uninitialized(p[7..8]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
