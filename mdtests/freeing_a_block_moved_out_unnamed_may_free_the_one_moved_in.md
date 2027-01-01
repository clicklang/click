# Freeing a block moved out unnamed may free the one moved in

`take` hands back a block without saying it is `p`. It may be, so after
`free(q)` the next `malloc` may return `p`'s address. The comparison can be 1,
and nothing shows that `p`'s block is live.

```c filename=t.c
#include <stdlib.h>
void put(int *p);
int *take(void);

int go(void) {
    int *p = malloc(4);
    if (p == 0) return 0;
    *p = 5;
    unsigned long n = (unsigned long)p;
    put(p);
    int *q = take();
    free(q);
    int *r = malloc(4);
    if (r == 0) return 0;
    int e = ((unsigned long)r == n);
    free(r);
    return e;
}
```

```click
verifying "t.c";

resource owner(p: int32*) {
    owns allocation(p, 4u64);
    owns *p;
}

abstract resource full();

extern void put(int32* p) {
    moves_in owner(p);
    produces full();
}

extern int32* take() {
    consumes full();
    moves_out owner(result);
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
        step_until(statement(6).entry);
        unfold(owner(q));
        step_until(statement(8).entry);
        if (r == 0) {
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
