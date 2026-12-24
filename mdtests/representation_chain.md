# A pair of calls composes by transitivity

The intermediate buffer is a second writable range. The caller can use
the equality even though the typed-cell transfer rule requires a single
writable range.

```c filename=relay.c
#include <string.h>
void via(unsigned char *d, unsigned char *tmp, const unsigned char *s, size_t n) {
    memcpy(tmp, s, n);
    memcpy(d, tmp, n);
}

void observe(unsigned char *d, unsigned char *tmp, const unsigned char *s, size_t n) {
    via(d, tmp, s, n);
}
```

```click
verifying "relay.c";
void via(uint8* d, uint8* tmp, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies tmp != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(tmp[0..n]);
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

void observe(uint8* d, uint8* tmp, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies tmp != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(tmp[0..n]);
    owns uninitialized(d[0..n]);
    ensures true;
} by {
    step();
    have representation(d[0..n]) == old(representation(s[0..n])) by { close(); }
}
```

```expect
pass
```
