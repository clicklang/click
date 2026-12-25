# A byte index keeps to the padding of each struct

`8*i + 3` is the last padding byte of `s[i]`.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(const struct record *s, int i) {
    int r;
    r = ((const unsigned char *)(const void *)s)[8 * i + 3];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(const struct record* s, int32 i) {
    views s[0..4];
    requires 0 <= i and i < 4;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
