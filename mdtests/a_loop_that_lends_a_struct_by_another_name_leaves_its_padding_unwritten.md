# A loop that lends a struct by another name leaves its padding unwritten

`q` is `o`, so the byte written through `p` is not known written after `copy`.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct record *o, struct record *q, const struct record *s, int n) {
    unsigned char *p = (unsigned char *)(void *)o;
    p[1] = 5;
    for (int i = 0; i < n; i++)
        copy(q, s);
    return p[1];
}
```

```click
verifying "padding.c";
void copy(struct record* d, const struct record* s) {
    owns *d;
    views *s;
}
int32 f(struct record* o, struct record* q, const struct record* s, int32 n) {
    owns *o;
    views *s;
    requires q == o;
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
