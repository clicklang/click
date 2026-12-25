# A loop that lends an indexed struct leaves its padding unwritten

`k` may be 0, so the byte written before the loop is not known written after it.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct record *o, const struct record *s, int k, int n) {
    unsigned char *p = (unsigned char *)(void *)o;
    p[1] = 5;
    for (int i = 0; i < n; i++)
        copy(o + k, s);
    return p[1];
}
```

```click
verifying "padding.c";
void copy(struct record* d, const struct record* s) {
    owns *d;
    views *s;
}
int32 f(struct record* o, const struct record* s, int32 k, int32 n) {
    owns o[0..4];
    views *s;
    requires 0 <= k;
    requires k < 4;
    requires aligned(o + k, 4);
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
