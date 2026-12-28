# A copy to a local leaves padding written at an index unwritten

The byte was written through `a + i` and is copied over through `a`.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(const struct record *s, int i) {
    struct record a[2];
    unsigned char *p = (unsigned char *)(void *)a;
    a[0].c = 1;
    a[0].x = 2;
    a[1].c = 3;
    a[1].x = 4;
    unsigned char *q = (unsigned char *)(void *)(a + i);
    q[1] = 5;
    copy1(a, s);
    return q[1];
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(const struct record* s, int32 i) {
    views *s;
    requires i == 0;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
