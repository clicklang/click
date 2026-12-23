# A value a call wrote into calloc memory is read back

The contract of `set` states the new value, which `f` reads through `p`.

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
    if (!p) return 5;
    int *q = p;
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
    ensures q[1] == 5;
}

int32 f() {
    ensures result == 5;
}
```

```expect
pass
```
