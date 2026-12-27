# A live object at the end of a freed block stays usable

`s` is `q`, which `f` still views, and `t` is the end of that array. The block
at `p` ends where the array starts, but `free(p)` leaves both usable.

```c filename=t.c
#include <stdlib.h>
int *id(int *x);
int f(int *p, int *q) {
    int *s = id(q);
    int *t = id(q + 4);
    free(p);
    return s != t;
}
```

```click
verifying "t.c";
extern int32* id(int32* x) {
    ensures result == x;
}
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires q == p + 1;
    views q[0..4];
    ensures 0 <= result;
}
```

```expect
pass
```
