# A loop that lends a nested struct leaves its padding unwritten

`copy` promises the fields of `o->r` back and not its padding, so the byte
written before the loop is not known written after it.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
struct outer { int y; struct record r; };

void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct outer *o, const struct record *s, int n) {
    unsigned char *p = (unsigned char *)(void *)o;
    p[5] = 5;
    for (int i = 0; i < n; i++)
        copy(&o->r, s);
    return p[5];
}
```

```click
verifying "padding.c";
void copy(struct record* d, const struct record* s) {
    owns *d;
    views *s;
}
int32 f(struct outer* o, const struct record* s, int32 n) {
    owns *o;
    views *s;
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
