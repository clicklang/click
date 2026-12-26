# Two parts named by one pointer and by an offset from it

`s[0..n]` and `(s + n)[0..m]` are adjacent, so the verifier may hold them as
`s[0..n + m]`. The parts are at most `PTRDIFF_MAX` bytes each, so `n + m` does
not wrap, and each part can be used and returned as the contract writes it.

```c filename=parts.c
#include <string.h>

void clear(unsigned char *s, size_t n, size_t m) {
    memset(s, 0, n);
    memset(s + n, 0, m);
}

int look(const unsigned char *s, size_t n, size_t m) {
    return 0;
}
```

```click
verifying "parts.c";

void clear(uint8 *s, uint64 n, uint64 m) {
    requires s != 0;
    requires 0 < m;
    owns s[0..n];
    owns (s + n)[0..m];
}

int32 look(const uint8 *s, uint64 n, uint64 m) {
    views s[0..n];
    views (s + n)[0..m];
    ensures result == 0;
}
```

```expect
pass
```
