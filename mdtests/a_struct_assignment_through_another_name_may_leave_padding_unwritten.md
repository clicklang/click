# A struct assignment through another name may leave padding unwritten

`q` points to the local `a`.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
struct record *same(struct record *d) { return d; }

int f(struct record *d, const struct record *s) {
    struct record a;
    unsigned char *p = (unsigned char *)(void *)&a;
    a.c = 1;
    a.x = 2;
    p[1] = 5;
    struct record *q = same(&a);
    *q = *s;
    return p[1];
}
```

```click
verifying "padding.c";
struct record* same(struct record* d) {
    ensures result == d;
}
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
