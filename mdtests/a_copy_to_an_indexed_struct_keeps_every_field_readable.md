# A copy to an indexed struct keeps every field readable

`a[0].x` is a field whether or not the copy went to `a[0]`.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *a, const struct record *s, int i) {
    int r;
    copy1(a + i, s);
    r = a[0].x;
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* a, const struct record* s, int32 i) {
    owns a[0..4];
    views *s;
    requires 0 <= i and i < 4;
    requires aligned(a + i, 4);
    ensures result == result;
}
```

```expect
pass
```
