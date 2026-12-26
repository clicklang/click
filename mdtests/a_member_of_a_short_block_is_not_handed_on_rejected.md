# A callee learns no more of a member than its block holds

The program may select `n->z` from a block of 8 bytes, which ends inside `z`.
A claim about the pointer is held to the block as well as to the member.

```c filename=run.c
#include <stdlib.h>

struct b { int x; int z[6]; int w; };

int h(int *q) {
    int *end = q + 6;
    return 0;
}

int f(void) {
    struct b *n = malloc(8);
    if (n == 0) {
        return 0;
    }
    h(n->z);
    free(n);
    return 0;
}
```

```click
verifying "run.c";

int32 h(int32* q) {
    requires defined(q + 6);
    ensures result == 0;
}

int32 f() {
    ensures result == 0;
}
```

```expect
fail: precondition clause 1 of `h`
```
