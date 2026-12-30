# A loop copies bytes into a local struct `memset` wrote

Each pass may leave the padding of `l` unwritten, but its fields are written.

```c filename=a.c
#include <string.h>
struct pair { int *p; int k; };
int f(const struct pair *q, int n) {
    struct pair l;
    unsigned char *b = (unsigned char *)(void *)&l;
    memset(&l, 0, sizeof(l));
    for (int i = 0; i < n; i++) {
        memcpy(&l, q + i, sizeof(l));
    }
    return l.k == 0 ? b[8] : 1;
}
int g(const struct pair *q, int n) {
    struct pair l;
    unsigned char *b = (unsigned char *)(void *)&l;
    memset(&l, 0, sizeof(l));
    for (int i = 0; i < n; i++) {
        const void *from = q + i;
        memcpy(&l, from, sizeof(l));
    }
    return l.k == 0 ? b[8] : 1;
}
```

```click
verifying "a.c";
int32 f(const struct pair* q, int32 n) {
    views q[0..n];
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= n; decreases n - i; }
}
int32 g(const struct pair* q, int32 n) {
    views q[0..n];
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= n; decreases n - i; }
}
```

```expect
pass
```
