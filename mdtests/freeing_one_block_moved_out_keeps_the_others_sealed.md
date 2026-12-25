# Freeing one block moved out keeps the others sealed

`take` says which block it hands back, so freeing `a` through `c` says
nothing about `b`, which keeps its value until it is taken.

```c filename=t.c
#include <stdlib.h>
void put(int *p);
int *take(int *p);

int go(void) {
    int *a = malloc(4);
    if (a == 0) return 5;
    int *b = malloc(4);
    if (b == 0) {
        free(a);
        return 5;
    }
    *a = 3;
    *b = 5;
    put(a);
    put(b);
    int *c = take(a);
    free(c);
    int *d = take(b);
    int r = *d;
    free(d);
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

extern int32* take(int32* p) {
    consumes held(p);
    moves_out owner(result);
    ensures result == p;
}

int32 go() {
    ensures result == 5;
} by {
    step();
    step();
    if (a == 0) {
        step_until(function.exit);
        close();
    } else {
        step_until(statement(3).entry);
        if (b == 0) {
            step_until(function.exit);
            close();
        } else {
            step_until(call(put, 0).entry);
            fold(owner(a));
            step_until(call(put, 1).entry);
            fold(owner(b));
            step_until(statement(9).entry);
            unfold(owner(c));
            step_until(statement(11).entry);
            unfold(owner(d));
            step_until(function.exit);
            close();
        }
    }
}
```

```expect
pass
```
