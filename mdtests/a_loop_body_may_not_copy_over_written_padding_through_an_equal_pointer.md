# A loop body may not copy over written padding through an equal pointer

`q` is `d`, so each pass may put the unwritten padding of `*s` over `p[1]`.
The loop head holds that byte as written.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *d, struct record *q, const struct record *s, int n) {
    int r = 0;
    int i = 0;
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    while (i < n) {
        copy1(q, s);
        i = i + 1;
    }
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* d, struct record* q, const struct record* s, int32 n) {
    owns *d;
    views *s;
    requires q == d;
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
