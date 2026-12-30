# `memcpy`, `memset` and `memcmp` accept a count of zero at non-null pointers

A zero count needs no bytes, only non-null pointers. A caller that knows the
count isn't zero, or owns or views at least one byte, owes nothing more.

```c filename=empty.c
#include <string.h>
int empty(unsigned char *p, const unsigned char *q) {
    memcpy(p, q, 0);
    memset(p, 0, 0);
    int order = memcmp(p, q, 0);
    if (p == 0 || q == 0) return 1;
    return 2;
}
void some(unsigned char *p, const unsigned char *q, unsigned long n) {
    memset(p, 0, n);
    memcpy(p, q, n);
}
void guarded(unsigned char *p, const unsigned char *q, unsigned long n) {
    if (n != 0) memcpy(p, q, n);
}
void buffer(unsigned char *p, unsigned long n) {
    memset(p, 0, n);
}
```

```click
import click::bytes;

verifying "empty.c";

int32 empty(uint8* p, const uint8* q) {
    requires p != 0;
    requires q != 0;
    ensures result == 2;
}

void some(uint8* p, const uint8* q, uint64 n) {
    requires 0u64 < n;
    owns p[0..n];
    views q[0..n];
    ensures 0 == 0;
} by {
    step_until(call(memcpy, 0).entry);
    have forall (k: uint64) { 0u64 <= k and k < n implies defined(q[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < n by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < n implies defined(q[k]) }), k);
                apply(click::separation::contains_element(q, 0u64, n, k));
                have separate(statement(0).footprint, memory(q[k])) by {
                    apply(click::separation::separate_restrict(memory(p[0u64..n]), memory(q[0u64..n]), statement(0).footprint, memory(q[k])));
                }
                close();
            }
        }
    }
    step();
    apply(bytes::copied_bytes(p, at(call(memcpy, 0).entry, q), n));
    step_until(function.exit);
    close();
}

void guarded(uint8* p, const uint8* q, uint64 n) {
    owns p[0..n];
    views q[0..n];
    ensures 0 == 0;
} by {
    if n != 0u64 {
        step();
        step();
        apply(bytes::copied_bytes(p, old(q), n));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}

void buffer(uint8* p, uint64 n) {
    requires n <= 16u64;
    owns p[0u64..16u64];
    ensures 0 == 0;
} by {
    apply(click::separation::viewable_offset_nonnull(p, 0u64, 16u64, 0u64));
}
```

```expect
pass
```
