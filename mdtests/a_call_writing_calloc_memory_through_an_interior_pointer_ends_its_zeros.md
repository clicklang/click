# A call writing calloc memory through an interior pointer ends its zeros

`q` equals `p + 1`, so `set` writes `p[1]`.

```c filename=t.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
void set(int *q) {
    *q = 5;
}
int f(void) {
    int *p = calloc(2, 4);
    if (!p) return 0;
    int *q = same(p + 1);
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
    owns *q;
}

int32 f() {
    ensures result == 0;
}
```

```expect
fail: unclosed goal
```
