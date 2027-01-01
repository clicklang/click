# A call given an abstract owner may free the block it holds

`destroy` takes the block out of its owner and frees it. The next `malloc`
may return the same address, so the comparison can be 1, and nothing shows that
the block `n` came from is live.

```c filename=t.c
#include <stdlib.h>
void put(int *p);
void take(int *p);

void destroy(int *p) {
    take(p);
    free(p);
}

int go(void) {
    int *p = malloc(4);
    if (p == 0) return 0;
    *p = 5;
    unsigned long n = (unsigned long)p;
    put(p);
    destroy(p);
    int *q = malloc(4);
    if (q == 0) return 0;
    int r = ((unsigned long)q == n);
    free(q);
    return r;
}
```

```click
verifying "t.c";

resource owner(p: int32*) {
    owns allocation(p, 4u64);
    owns *p;
}

abstract resource held(p: int32*);

extern void put(int32* p) {
    moves_in owner(p);
    produces held(p);
}

extern void take(int32* p) {
    consumes held(p);
    moves_out owner(p);
}

void destroy(int32* p) {
    consumes held(p);
} by {
    step();
    unfold(owner(p));
    step_until(function.exit);
}

int32 go() {
    ensures result == 0;
} by {
    step();
    step();
    if (p == 0) {
        step_until(function.exit);
        close();
    } else {
        step_until(call(put, 0).entry);
        fold(owner(p));
        step();
        step();
        step();
        step();
        if (q == 0) {
            step_until(function.exit);
            close();
        } else {
            step_until(function.exit);
            close();
        }
    }
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
