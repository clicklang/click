# `memcpy` copies a padded struct between parameters

The padding goes across unwritten, which `owns *d` does not object to, and the
fields are as readable as before.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
    return d->x == d->x;
}
```

```click
verifying "padding.c";
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == 1;
} by {
    step();
    have defined(d->c) by { close(); }
    have defined(d->x) by { close(); }
    step();
    close();
}
```

```expect
pass
```
