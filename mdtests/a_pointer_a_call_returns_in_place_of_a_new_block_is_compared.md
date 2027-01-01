# A pointer a call returns in place of a new block is compared with any pointer

The contract of `other` says that the result is the older pointer it was given. The
result of `pick` may be the new block, which matters only to a comparison of that
result: a null test and `z == q` are allowed.

```c filename=t.c
#include <stdlib.h>
int *other(int *p, int *r) {
    return r;
}
int *pick(int *p, int c) {
    if (c > 0) {
        return p;
    }
    return 0;
}
int f(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *m = other(n, q);
    int d = m == q;
    free(n);
    return d;
}
int g(int **a, int *q, int c) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int *m = pick(n, c);
    int *z = a[0];
    int d = m == 0 || z == q;
    free(n);
    return d;
}
```

```click
verifying "t.c";

int32* other(int32* p, int32* r) {
    ensures result == r;
}

int32* pick(int32* p, int32 c) {
    ensures result == p or result == 0;
}

int32 f(int32* q) {
    views q[0..1];
    ensures result == 0 or result == 1;
}

int32 g(int32** a, int32* q, int32 c) {
    owns a[0..1];
    owns a[0][0..1];
    views q[0..1];
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
