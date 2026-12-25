# A callee range whose byte count fits is supplied by a block

The control for
`a_callee_range_whose_byte_count_wraps_needs_more_than_its_residue.md`: two
8-byte elements are the block's 16 bytes.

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
    return f(2);
}
```

```click
verifying "t.c";
void g(int64 *r, int32 m) {
    owns uninitialized(r[0..m]);
    requires m == 2;
    ensures true;
}

int32 f(int32 m) {
    requires m == 2;
    ensures true;
}

int32 main() {
    ensures true;
}
```

```expect
pass
```
