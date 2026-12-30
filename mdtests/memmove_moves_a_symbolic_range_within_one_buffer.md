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
    have forall (k: uint64) { 0u64 <= k and k < n implies defined((p + 1)[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k + 1u64 and to_integer(k + 1u64) < to_integer(n + 1u64) by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < to_integer(n + 1u64) implies defined(p[k]) }, k + 1u64);
                have p + (k + 1u64) == (p + 1) + k by { close(); }
                close();
            }
        }
    }
    step(memmove, { before: 0u64, after: 1u64 });
    apply(bytes::copied_bytes(p, old(p + 1), n));
}

void make_room(uint8* p, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns p[0u64..n + 1u64];
    ensures bytes::equal(p + 1, 0u64, old(p), 0u64, n);
} by {
    have forall (k: uint64) { 0u64 <= k and k < n implies defined((p)[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < to_integer(n + 1u64) by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < to_integer(n + 1u64) implies defined(p[k]) }, k);
                close();
            }
        }
    }
    step(memmove, { before: 1u64, after: 0u64 });
    apply(bytes::copied_bytes(p + 1, old(p), n));
    have forall (k: uint64) { 1u64 <= k and k < to_integer(n + 1u64) implies defined(p[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k - 1u64 and k - 1u64 < n by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < n implies defined((p + 1)[k]) }, k - 1u64);
                have defined((p + 1)[k - 1u64]) by { close(); }
                have to_integer(k - 1u64) == to_integer(k) - 1 by { close(); }
                have (p + 1) + (k - 1u64) == p + k by { close(); }
                close();
            }
        }
    }
}

void apart(uint8* p, const uint8* q, uint64 n) {
    requires 0u64 < n;
    views q[0u64..n];
    owns p[0u64..n];
    ensures bytes::equal(p, 0u64, old(q), 0u64, n);
} by {
    step(memmove, { before: n, after: 0u64 });
    apply(bytes::copied_bytes(p, old(q), n));
}

void onto_itself(uint8* p, uint64 n) {
    requires 0u64 < n;
    owns p[0u64..n];
    ensures bytes::equal(p, 0u64, old(p), 0u64, n);
} by {
    step(memmove, { before: 0u64, after: 0u64 });
    apply(bytes::copied_bytes(p, old(p), n));
}
```

```expect
pass
```
