# memmove moves a symbolic range within one buffer

The ranges of `memmove` may overlap. The caller says how many source bytes lie
before the destination and how many lie after it.

```c filename=move.c
#include <string.h>
void drop_first(unsigned char *p, unsigned long n) { memmove(p, p + 1, n); }
void make_room(unsigned char *p, unsigned long n) { memmove(p + 1, p, n); }
void apart(unsigned char *p, const unsigned char *q, unsigned long n) { memmove(p, q, n); }
void onto_itself(unsigned char *p, unsigned long n) { memmove(p, p, n); }
```

```click
import click::bytes;

verifying "move.c";

void drop_first(uint8* p, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns p[0u64..n + 1u64];
    ensures bytes::equal(p, 0u64, old(p + 1), 0u64, n);
} by {
    step(memmove, { before: 0u64, after: 1u64 });
}

void make_room(uint8* p, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns p[0u64..n + 1u64];
    ensures bytes::equal(p + 1, 0u64, old(p), 0u64, n);
} by {
    step(memmove, { before: 1u64, after: 0u64 });
}

void apart(uint8* p, const uint8* q, uint64 n) {
    requires 0u64 < n;
    views q[0u64..n];
    owns p[0u64..n];
    ensures bytes::equal(p, 0u64, old(q), 0u64, n);
} by {
    step(memmove, { before: n, after: 0u64 });
}

void onto_itself(uint8* p, uint64 n) {
    requires 0u64 < n;
    owns p[0u64..n];
    ensures bytes::equal(p, 0u64, old(p), 0u64, n);
} by {
    step(memmove, { before: 0u64, after: 0u64 });
}
```

```expect
pass
```
