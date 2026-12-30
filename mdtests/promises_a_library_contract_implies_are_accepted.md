# Promises on unused prototypes and on specified library functions are accepted

C library headers state promises about most functions. One on a function that
the file neither defines nor uses changes nothing. A call to `memset` or `fabs`
that meets its Click contract keeps the promise its header states. `restrict`
in a prototype has no effect.

```c filename=promise.c
#include <string.h>
#include <math.h>
void *memset(void *s, int c, size_t n) __attribute__((nonnull(1)));
void *memcpy(void *restrict to, const void *restrict from, size_t n)
    __attribute__((nonnull(1, 2)));
double fabs(double x) __attribute__((const));
void unused_stop(void) __attribute__((noreturn));
int unused_test(int *p) __attribute__((nonnull));

double clear(unsigned char *p, double x) {
    memset(p, 0, 4);
    return fabs(x);
}
void copy(unsigned char *to, const unsigned char *from) {
    memcpy(to, from, 4);
}
```

```click
import click::bytes;

verifying "promise.c";

double clear(uint8* p, double x) {
    owns p[0..4];
    ensures 0 == 0;
}
void copy(uint8* to, const uint8* from) {
    owns to[0..4];
    views from[0..4];
    ensures 0 == 0;
} by {
    step();
    apply(bytes::copied_bytes(to, old(from), 4u64));
    step();
    close();
}
```

```expect
pass
```
