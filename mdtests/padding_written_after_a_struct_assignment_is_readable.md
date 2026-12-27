# Padding written after a struct assignment is readable

The store comes after the copy, so the byte is written.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *d, const struct record *s) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    *d = *s;
    p[1] = 5;
    r = p[1] + d->x * 0;
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == 5;
}
```

```expect
pass
```
