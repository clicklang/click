# Two `memset` calls leave the element after both unwritten

Neither one reaches `p[3]`.

```c filename=two_memsets_leave_the_byte_after_both_unwritten.c
#include <string.h>
void take(unsigned char *p, int n);
void lend(unsigned char *p, int n);
int f(int *p) {
    memset(p, 0, 12);
    memset(p, 0, 4);
    return p[3];
}
```

```click
verifying "two_memsets_leave_the_byte_after_both_unwritten.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
int32 f(int32* p) {
    consumes uninitialized(p[0..4]);
    produces uninitialized(p[0..4]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
