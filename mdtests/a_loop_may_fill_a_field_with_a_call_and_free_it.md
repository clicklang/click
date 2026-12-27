# A loop may fill a field with a call and free it

Each pass leaves `s->p` in a freed block. The next pass reads it only after
`init` has set it again.

```c filename=t.c
#include <stdlib.h>
struct buf {
    int *p;
    int len;
};
void init(struct buf *s);
void destroy(struct buf *s) { free(s->p); }
int f(struct buf *s, int n) {
    for (int i = 0; i < n; i++) {
        init(s);
        free(s->p);
    }
    return 0;
}
```

```click
verifying "t.c";

extern void init(struct buf* s) {
    owns *s;
    produces allocation(s->p, 4);
    produces (s->p)[0..1];
}

void destroy(struct buf* s) {
    owns *s;
    consumes allocation(s->p, 4);
    consumes (s->p)[0..1];
}

int32 f(struct buf* s, int32 n) {
    requires 0 <= n;
    owns *s;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
}
```

```expect
pass
```
