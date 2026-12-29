# A struct assignment between written padding leaves it written

Both objects hold written padding, so the target does whichever it keeps.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
int f(struct record *d, struct record *s) {
    unsigned char *p = (unsigned char *)(void *)d;
    unsigned char *q = (unsigned char *)(void *)s;
    p[1] = 5;
    q[1] = 6;
    q[2] = 6;
    q[3] = 6;
    *d = *s;
    return p[1] <= 255;
}
```

```click
verifying "padding.c";
int32 f(struct record* d, struct record* s) {
    owns *d;
    owns *s;
    ensures result == 1;
}
```

```expect
pass
```
