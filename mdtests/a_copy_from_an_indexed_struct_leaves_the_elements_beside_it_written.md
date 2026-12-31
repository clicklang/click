# A copy from an indexed struct leaves the elements beside it written

`v[1]` takes the padding of `q[i]`, but `memset` wrote that of `v[2]`, at byte 44.

```c filename=a.c
#include <string.h>
struct pair { int *p; int k; };
int f(const struct pair *q, int i) {
    struct pair v[3];
    unsigned char *b = (unsigned char *)(void *)v;
    memset(v, 0, 3 * sizeof(struct pair));
    memcpy(v + 1, q + i, sizeof(struct pair));
    return b[44];
}
```

```click
verifying "a.c";
int32 f(const struct pair* q, int32 i) {
    views q[0..4];
    requires 0 <= i and i < 4;
    ensures result == result;
}
```

```expect
pass
```
