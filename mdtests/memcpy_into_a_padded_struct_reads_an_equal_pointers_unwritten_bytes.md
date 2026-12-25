# A copy into a padded struct asks about its source under every name

`r` is the unwritten buffer, and `s` is another name for it. The copy would
leave the fields of `*d` unwritten.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *d, unsigned char *s, unsigned char *r) {
    memcpy(d, s, sizeof(*d));
    return d->x;
}

int g(void) {
    struct record d;
    unsigned char b[8];
    d.c = 0;
    d.x = 0;
    return f(&d, b, b);
}
```

```click
verifying "padding.c";
int32 f(struct record* d, uint8* s, uint8* r) {
    owns *d;
    requires s == r;
    owns uninitialized(r[0..8]);
    ensures result == result;
}
int32 g() {
    ensures result == result;
}
```

```expect
fail: representation copy with a possibly uninitialized source
```
