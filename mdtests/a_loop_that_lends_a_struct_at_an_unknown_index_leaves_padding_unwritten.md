# A loop that lends a struct at an unknown index leaves padding unwritten

Each pass may replace the byte written before the loop.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *o, struct record *s, int k, int n) {
    int r = 0;
    int i = 0;
    unsigned char *p = (unsigned char *)(void *)(o + k);
    p[1] = 5;
    while (i < n) {
        copy1(o + k, s);
        i = i + 1;
    }
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* o, struct record* s, int32 k, int32 n) {
    owns o[k..k+1];
    owns *s;
    requires 0 <= k;
    requires k < 100;
    requires aligned(o + k, 4);
    requires aligned(o + (k + 1), 4);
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
fail: read of uninitialized storage
```
