# A call writing calloc memory through a returned pointer ends its zeros

`q` equals `p`, so `set` writes `p[1]`. Every compiler returns 5, not the
`calloc` zero.

```c filename=t.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
void set(int *q) {
    q[1] = 5;
}
int f(void) {
    int *p = calloc(2, 4);
    if (!p) return 0;
    int *q = same(p);
    set(q);
    int r = p[1];
    free(p);
    return r;
}
```

```click
verifying "t.c";

int32* same(int32* p) {
    ensures result == p;
}

void set(int32* q) {
    owns q[1];
}

int32 f() {
    ensures result == 0;
}
```

```expect
fail: unclosed goal
```
