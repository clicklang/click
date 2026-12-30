# A call owns and views parts of one symbolic buffer

Taking the owned part splits the buffer, so what is left is lent for the view.

```c filename=parts.c
#include <string.h>
void copy(unsigned char *to, const unsigned char *from, unsigned long n);
void fill(unsigned char *p, unsigned long n);
void first_half(unsigned char *p, unsigned long n) { copy(p, p + n, n); }
void second_half(unsigned char *p, unsigned long n) { copy(p + n, p, n); }
void all_but_last(unsigned char *p, unsigned long n) { fill(p, n); }
void from_the_middle(unsigned char *p, unsigned long i, unsigned long m) {
    memcpy(p, p + i, i);
}
```

```click
import click::bytes;

verifying "parts.c";

extern void copy(uint8* to, const uint8* from, uint64 n) {
    owns to[0..n];
    views from[0..n];
}

extern void fill(uint8* p, uint64 n) {
    owns p[0..n];
    views p[n..n + 1u64];
}

void first_half(uint8* p, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns p[0..n + n];
}

void second_half(uint8* p, uint64 n) {
    requires 0u64 < n;
    requires n < 1000u64;
    owns p[0..n + n];
}

void all_but_last(uint8* p, uint64 n) {
    requires n < 1000u64;
    owns p[0..n + 1u64];
}

void from_the_middle(uint8* p, uint64 i, uint64 m) {
    requires 0u64 < i;
    requires i < m;
    requires m < 1000u64;
    requires to_integer(i) <= to_integer(m - i);
    owns p[0..m];
    ensures bytes::equal(p, 0u64, old(p + i), 0u64, i);
} by {
    have forall (k: uint64) { 0u64 <= k and k < i implies defined((p + i)[k]) } by {
        intro() {
            intro() {
                have 0u64 <= i + k and to_integer(i + k) < m by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < m implies defined(p[k]) }, i + k);
                have defined(p[i + k]) by { close(); }
                have p + (i + k) == (p + i) + k by { close(); }
                close();
            }
        }
    }
    step();
    apply(bytes::copied_bytes(p, old(p + i), i));
    step();
    close();
}
```

```expect
pass
```
