# A copy to an indexed local leaves its padding unwritten

`a + i` is `a`, so the copy may put unwritten padding over `p[1]`.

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
    p[1] = 5;
    copy1(a + i, s);
    return p[1];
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
