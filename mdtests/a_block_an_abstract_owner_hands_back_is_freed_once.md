# A block an abstract owner hands back is freed once

`get` returns the address `malloc` gave, so freeing both names frees one block
twice. `mdtests/a_block_an_abstract_owner_hands_back_can_be_freed.md` frees it
once.

```c filename=t.c
#include <stdlib.h>

void put(int *p);
void bump(int *p);
int *get(int *p);

void go(void) {
    int *b = malloc(4);
    if (b == NULL) return;
    *b = 5;
    put(b);
    bump(b);
    int *d = get(b);
    free(d);
    free(b);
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

extern void bump(int32* p) {
    owns held(p);
}

extern int32* get(int32* p) {
    consumes held(p);
    moves_out owner(result);
    ensures result == p;
}

void go() {
    ensures true;
} by {
    step();
    step();
    if b == 0 {
        step_until(function.exit);
        close();
    } else {
        step_until(call(put, 0).entry);
        fold(owner(b));
        step_until(call(get, 0).entry);
        step();
        step();
        unfold(owner(d));
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: cannot free an allocation whose lifetime has already ended
```
