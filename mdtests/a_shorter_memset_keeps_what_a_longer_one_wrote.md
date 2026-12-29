# A shorter `memset` keeps what a longer one wrote

Both start at `p`. The bytes only the first one wrote are still written.

```c filename=a_shorter_memset_keeps_what_a_longer_one_wrote.c
#include <string.h>
void take(unsigned char *p, int n);
void lend(unsigned char *p, int n);
int f(int *p) {
    memset(p, 0, 12);
    memset(p, 0, 4);
    return p[2];
}
```

```click
verifying "a_shorter_memset_keeps_what_a_longer_one_wrote.c";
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
pass
```
