# Written storage is read through a returned pointer

Each element is written under one spelling and read under the other.

```c filename=t.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
int first(int *q) {
    return q[0];
}
int f(void) {
    int a[2];
    int *q = same(a);
    a[0] = 1;
    q[1] = 2;
    int s = first(q);
    int r = q[0] + a[1] * 10 + s * 100;
    int *p = malloc(8);
    if (!p) return r;
    int *z = same(p);
    p[0] = 3;
    z[1] = 4;
    int t = z[0] * p[1];
    free(p);
    return r + t - 12;
}
```

```click
verifying "t.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 first(int32* q) {
    views q[0..2];
    ensures result == q[0];
}

int32 f() {
    ensures result == 121;
}
```

```expect
pass
```
