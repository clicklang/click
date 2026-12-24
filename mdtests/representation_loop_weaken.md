# Forwarding cannot drop the byte loop initialization requirement

```c filename=copy.c
#include <string.h>
void copy(unsigned char *d, const unsigned char *s, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        d[i] = s[i];
    }
}
void forward(unsigned char *d, const unsigned char *s, size_t n) {
    copy(d,s,n);
}
```

```click
verifying "copy.c";
void copy(uint8* d, const uint8* s, uint64 n) {
    requires initialized(s[0..n]);
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i <= n;
        invariant representation(d[0..i]) == representation(s[0..i]);
        owns d[0..n];
    }
}
void forward(uint8* d, const uint8* s, uint64 n) {
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}
```

```expect
fail: representation equality requires a forwarding call
```
