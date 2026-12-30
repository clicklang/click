# A loop body may not copy over a member's written padding

Byte 5 of `*o` is padding of `o->r`, which each pass copies `*s` into.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
struct outer { int y; struct record r; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct outer *o, const struct record *s, int n) {
    int r = 0;
    int i = 0;
    unsigned char *p = (unsigned char *)(void *)o;
    p[5] = 5;
    while (i < n) {
        copy1(&o->r, s);
        i = i + 1;
    }
    r = p[5];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct outer* o, const struct record* s, int32 n) {
    owns *o;
    views *s;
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
