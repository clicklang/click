# A loop may lend an indexed struct

No element has written padding, wherever `k` lands.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(struct record *o, const struct record *s, int k, int n) {
    for (int i = 0; i < n; i++)
        copy(o + k, s);
    return o[0].x;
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
pass
```
