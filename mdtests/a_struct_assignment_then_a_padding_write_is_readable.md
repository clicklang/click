# A padding byte written after a struct assignment is readable

The write after the assignment is what the read finds.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
int f(struct record *d, const struct record *s) {
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    *d = *s;
    p[1] = 6;
    return p[1];
}
```

```click
verifying "padding.c";
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == 6;
}
```

```expect
pass
```
