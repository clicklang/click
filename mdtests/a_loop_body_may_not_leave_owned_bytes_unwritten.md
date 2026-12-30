# A loop body may not leave owned bytes unwritten

`f` is given all eight bytes initialized. The copy in the loop may leave the
padding unwritten.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *d, const struct record *s, int n) {
    int r = 0;
    int i = 0;
    unsigned char *p = (unsigned char *)(void *)d;
    while (i < n) { copy1(d, s); i = i + 1; }
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* d, const struct record* s, int32 n) {
    owns (d as (uint8*))[0..8];
    views *s;
    requires 0 <= n;
    requires aligned(d, 4);
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= n; decreases n - i; }
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
