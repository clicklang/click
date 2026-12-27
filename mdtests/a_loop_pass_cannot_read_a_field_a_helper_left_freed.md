# A loop pass cannot read a field a helper left freed

`free_node` consumes the block, so a pass that reached the call leaves `s->p`
pointing into it. The next pass compares that pointer.

```c filename=t.c
#include <stdlib.h>
struct buf {
    int *p;
    int len;
};
void free_node(int *p) { free(p); }
int f(struct buf *s, int n) {
    int c = 0;
    for (int i = 0; i < n; i++) {
        int *m = malloc(4);
        if (m != 0) {
            *m = 1;
            c = s->p == 0;
            s->p = m;
            free_node(s->p);
        }
    }
    return c;
}
```

```click
verifying "t.c";

void free_node(int32* p) {
    consumes allocation(p, 4);
    consumes *p;
}

contract void Look(int32* p) {
    ensures true;
}

int32 f(struct buf* s, int32 n) {
    requires 0 <= n;
    owns *s;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        invariant c == 0 or c == 1;
        decreases n - i;
    }
}
```

```expect
fail: the next pass of the loop may read a pointer cell that this pass leaves pointing into a freed allocation
```
