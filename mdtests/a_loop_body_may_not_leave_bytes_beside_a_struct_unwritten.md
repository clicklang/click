# A loop body may not leave bytes beside a struct unwritten

`o[0]` has padding nothing wrote, but bytes 8 to 16 are owned as plain bytes
and so readable at the loop head.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *o, const struct record *s, int n) {
    int r = 0;
    int i = 0;
    unsigned char *p = (unsigned char *)(void *)o;
    while (i < n) {
        copy1(o + 1, s);
        i = i + 1;
    }
    r = p[9];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* o, const struct record* s, int32 n) {
    owns o[0..1];
    owns (o as (uint8*))[8..16];
    views *s;
    requires aligned(o + 1, 4);
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= n; decreases n - i; }
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
