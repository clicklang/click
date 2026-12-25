# A loop may lend a struct by another name

`q` is `o`, whose padding nobody wrote. The fields are readable after the loop.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct record *o, struct record *q, const struct record *s, int n) {
    for (int i = 0; i < n; i++)
        copy(q, s);
    return o->x;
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
pass
```
