# A copy hands on the padding memset wrote

`memset` writes every byte of `e`, padding included, so the copy does too.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
int f(struct record *d, struct record *e) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    memset(e, 0, 8);
    memcpy(d, e, 8);
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
int32 f(struct record* d, struct record* e) {
    owns *d;
    owns *e;
    ensures result == result;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
