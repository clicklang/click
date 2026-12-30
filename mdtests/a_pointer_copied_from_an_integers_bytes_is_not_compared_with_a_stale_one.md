# A pointer copied from an integer's bytes is not compared with a stale one

`p` holds the bytes of an integer made from the new block's pointer, so it may
be that pointer, although no pointer was ever copied into it. The unrelated `if`
in between hides nothing.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q, int c) {
    int *n = make();
    uintptr_t i = (uintptr_t)n;
    int *p;
    memcpy(&p, &i, sizeof(p));
    int z = 0;
    if (c) {
        z = 1;
    }
    int same = p == q;
    free(n);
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

int32 f(int32* q, int32 c) {
    ensures 0 == 0;
} by {
    step_until(statement(5).entry);
    branch {
        true => {
            step();
        }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
