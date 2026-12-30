# A `_Bool` read after a representation copy owes its byte

The copy may put any byte in the flag, so `v->b` need not be 0 or 1.
GCC returns the byte 2 when `x[4]` is 2.

```c filename=flag_copy.c
#include <string.h>

struct s { int a; _Bool b; };

void copy(unsigned char *d, const unsigned char *s, size_t n) {
    memcpy(d, s, n);
}

int f(struct s *v, const unsigned char *x) {
    copy((unsigned char *)(void *)v, x, 8);
    return v->b;
}
```

```click
verifying "flag_copy.c";

void copy(uint8* d, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

int32 f(struct s* v, const uint8* x) {
    owns *v;
    views x[0..8];
    ensures result <= 1;
}
```

```expect
fail: read of a `_Bool` whose byte may not be 0 or 1
```
