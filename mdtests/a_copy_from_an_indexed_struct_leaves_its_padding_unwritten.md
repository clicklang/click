# A copy from an indexed struct leaves its padding unwritten

`v[1]` takes the padding of `q[i]`, at byte 28, as unwritten as it is there.

```c filename=a.c
#include <string.h>
struct pair { int *p; int k; };
int f(const struct pair *q, int i) {
    struct pair v[3];
    unsigned char *b = (unsigned char *)(void *)v;
    memset(v, 0, 3 * sizeof(struct pair));
    memcpy(v + 1, q + i, sizeof(struct pair));
    return b[28];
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
fail:read of uninitialized storage
```
