# A callee range whose byte count wraps needs more than its residue

`536870914 * 8` is `2^32 + 16`, which is 16 in a 32-bit word. The callee needs
4 GiB and 16 bytes, so the caller's 16-byte block does not supply its range.

```c filename=t.c
#include <stdlib.h>

void g(long *r, int m) {
    r[m - 1] = 5;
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
    return f(536870914);
}
```

```click
verifying "t.c";
void g(int64 *r, int32 m) {
    owns uninitialized(r[0..m]);
    requires m == 536870914;
    ensures true;
}

int32 f(int32 m) {
    requires m == 536870914;
    ensures true;
}

int32 main() {
    ensures true;
}
```

```expect
fail: missing resource fact `owns ((char *)p)[0..(m * 8)]`
```
