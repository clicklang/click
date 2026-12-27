# A loop may copy fields while it frees another block

No pass stores the block it frees in a field, so the pointers it copies from one
object to another are none that it freed. The fields stay usable in the next
pass, also when an inner loop writes them.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(struct box *b, struct box *c, int *r) {
    int same = 0;
    int *m = 0;
    int i = 0;
    while (i < 2) {
        m = make();
        free(m);
        same = c->p == r;
        *c = *b;
        int j = 0;
        while (j < 2) {
            b->q = b->p;
            j = j + 1;
        }
        i = i + 1;
    }
    return same;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct box* b, struct box* c, int32* r) {
    owns *b;
    owns *c;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;

        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 2;
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
