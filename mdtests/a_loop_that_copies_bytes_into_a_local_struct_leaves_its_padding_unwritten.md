# A loop that copies bytes into a local struct leaves its padding unwritten

Byte 12 of `l` is padding, which `memcpy` takes from `q + i` as unwritten as it is there.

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
    return b[12];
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
```

```expect
fail:the loop body leaves memory uninitialized that was initialized at the loop head
```
