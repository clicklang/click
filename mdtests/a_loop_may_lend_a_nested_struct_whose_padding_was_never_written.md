# A loop may lend a nested struct whose padding was never written

Nothing at the loop head could read the padding, so the loop loses nothing.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
struct outer { int y; struct record r; };

void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct outer *o, const struct record *s, int n) {
    for (int i = 0; i < n; i++)
        copy(&o->r, s);
    return o->r.x;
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
pass
```
