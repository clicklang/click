# A copy into a padded struct from written bytes under another name

The bytes at `r` are initialized, so `s` names written bytes and the copy
leaves every field of `*d` written.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *d, unsigned char *s, unsigned char *r) {
    memcpy(d, s, sizeof(*d));
    return d->x;
}
```

```click
verifying "padding.c";
int32 f(struct record* d, uint8* s, uint8* r) {
    owns *d;
    requires s == r;
    views r[0..8];
    ensures result == result;
}
```

```expect
pass
```
