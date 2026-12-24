# A callee range that starts at the block is supplied

The control for `a_callee_range_whose_start_wraps_is_not_at_the_block_start.md`.

```c filename=t.c
#include <stdlib.h>

void g(long *r, int m) {
    r[m] = 5;
}

int f(int m) {
    void *v = malloc(16);
    if (v == 0) {
        return 0;
    }
    long *p = v;
    g(p, m);
    free(v);
    return 0;
}

int main(void) {
    return f(0);
}
```

```click
verifying "t.c";
void g(int64 *r, int32 m) {
    owns uninitialized(r[m..m + 2]);
    requires m == 0;
    ensures true;
}

int32 f(int32 m) {
    requires m == 0;
    ensures true;
}

int32 main() {
    ensures true;
}
```

```expect
pass
```
