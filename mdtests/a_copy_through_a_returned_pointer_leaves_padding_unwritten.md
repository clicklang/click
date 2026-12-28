# A copy through a returned pointer leaves padding unwritten

`z` is `d + 1`, so the call may replace the padding byte `p[9]`.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
struct record *id(struct record *d) { return d; }
int f(struct record *d, const struct record *s) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    struct record *z;
    p[9] = 5;
    z = id(d + 1);
    copy1(z, s);
    r = p[9];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
struct record* id(struct record* d) { ensures result == d; }
int32 f(struct record* d, const struct record* s) {
    owns d[0..2];
    views *s;
    requires aligned(d + 1, 4);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
