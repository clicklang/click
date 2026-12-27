# A function pointer named like a freeing function frees nothing

`free_node` is a parameter here, and its contract consumes nothing. The
function of the same name is not called, so no pass leaves `s->p` freed.

```c filename=t.c
#include <stdlib.h>
struct buf {
    int *p;
    int len;
};
void free_node(int *p) { free(p); }
int f(struct buf *s, int n, void (*free_node)(int *)) {
    int c = 0;
    for (int i = 0; i < n; i++) {
        free_node(s->p);
        c = s->p == 0;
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

int32 f(struct buf* s, int32 n, void (*free_node)(int32*)) {
    requires Look(free_node);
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
pass
```
