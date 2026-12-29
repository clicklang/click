# A call leaves unwritten what a longer `memset` wrote

The call takes `p[0]`, after two writes from the same start.

```c filename=a_call_unwrites_bytes_a_longer_memset_wrote.c
#include <string.h>
void take(unsigned char *p, int n);
void lend(unsigned char *p, int n);
int f(unsigned char *p) {
    memset(p, 0, 3);
    memset(p, 0, 1);
    take(p, 2);
    return p[1];
}
```

```click
verifying "a_call_unwrites_bytes_a_longer_memset_wrote.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
int32 f(uint8* p) {
    consumes uninitialized(p[0..4]);
    produces uninitialized(p[0..4]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
