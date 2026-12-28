# A byte `memset` that ends inside an element does not write it

Five bytes reach only half of `p[2]`.

```c filename=a_byte_memset_that_ends_inside_an_element_does_not_write_it.c
#include <string.h>
void take(unsigned char *p, int n);
void lend(unsigned char *p, int n);
int f(short *p) {
    memset(p, 0, 5);
    memset(p, 0, 2);
    return p[2];
}
```

```click
verifying "a_byte_memset_that_ends_inside_an_element_does_not_write_it.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
int32 f(int16* p) {
    consumes uninitialized(p[0..6]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
