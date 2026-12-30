# A copy of written bytes through a returned pointer writes padding

`z` is `d`, and every byte of `b` was written.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
struct record *id(struct record *d) { return d; }
int f(struct record *d, const unsigned char *b) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    struct record *z;
    z = id(d);
    memcpy(z, b, 8);
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
struct record* id(struct record* d) { ensures result == d; }
int32 f(struct record* d, const uint8* b) {
    owns *d;
    views b[0..8];
    ensures result == result;
}
```

```expect
pass
```
