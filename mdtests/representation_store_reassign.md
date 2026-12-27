# Reassigning a temporary loses its source fragment

```c filename=frame.c
#include <string.h>
void update(unsigned char *d, const unsigned char *s, size_t n, size_t i) {
    unsigned char byte = s[i];
    byte = 0;
    d[i] = byte;
}
```

```click
verifying "frame.c";
void update(uint8* d, const uint8* s, uint64 n, uint64 i) {
    requires i < n;
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[i..i + 1]) == old(representation(s[i..i + 1]));
}
```

```expect
fail: `ensures representation(d, i, (i + 1)) == old(representation(s, i, (i + 1)))` failed
```
