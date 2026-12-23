# A callee range whose start wraps is not at the block start

`536870912 * 8` is `2^32`, which is zero in a 32-bit word. The callee's two
elements start 4 GiB past the block, so the block does not supply them.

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
    return f(536870912);
}
```

```click
verifying "t.c";
void g(int64 *r, int32 m) {
    owns uninitialized(r[m..m + 2]);
    requires m == 536870912;
    ensures true;
}

int32 f(int32 m) {
    requires m == 536870912;
    ensures true;
}

int32 main() {
    ensures true;
}
```

```expect
fail: missing resource fact `owns ((char *)p)[(m * 8)..((m + 2) * 8)]`
```
