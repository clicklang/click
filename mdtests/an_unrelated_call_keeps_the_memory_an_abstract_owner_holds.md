# An unrelated call keeps the memory an abstract owner holds

`nop` is given no owner, so the block moved in by `put` stays live with its
value until `take` moves it out.

```c filename=t.c
#include <stdlib.h>
void put(int *p);
void take(int *p);
void nop(void);

int go(void) {
    int *p = malloc(4);
    if (p == 0) return 0;
    *p = 5;
    put(p);
    nop();
    take(p);
    int r = *p;
    free(p);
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

extern void nop() {
    ensures true;
}

int32 go() {
    ensures result == 0 or result == 5;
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
        unfold(owner(p));
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
