# An element lent at an index leaves the fields readable

Only the padding of `o[k]` may be unwritten, and the whole array goes back.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct record *o, const struct record *s, int k) {
    copy(o + k, s);
    return o[0].x;
}
```

```click
verifying "padding.c";
void copy(struct record* d, const struct record* s) {
    owns *d;
    views *s;
}
int32 f(struct record* o, const struct record* s, int32 k) {
    owns o[0..4];
    views *s;
    requires 0 <= k;
    requires k < 4;
    requires aligned(o + k, 4);
    ensures result == result;
}
```

```expect
pass
```
