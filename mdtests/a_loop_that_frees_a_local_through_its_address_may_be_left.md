# A loop that frees a local through its address may be left

The local is set again, or another block is used.

```c filename=t.c
#include <stdlib.h>
int *get(void);
void drop_at(int **x);
int set_again(void) {
    int *d = 0;
    int i = 0;
    int u = 0;
    do {
        d = get();
        drop_at(&d);
        i = i + 1;
    } while (i < 2);
    d = 0;
    u = d == 0;
    return u;
}

int set_again_after_two_breaks(void) {
    int *d = 0;
    int i = 0;
    int u = 0;
    while (1) {
        d = get();
        if (i == 1) {
            drop_at(&d);
            break;
        }
        drop_at(&d);
        i = i + 1;
        if (i >= 2) {
            break;
        }
    }
    d = 0;
    u = d == 0;
    return u;
}

int another_block(void) {
    int *d = 0;
    int *e = 0;
    int i = 0;
    int u = 0;
    e = get();
    do {
        d = get();
        drop_at(&d);
        i = i + 1;
    } while (i < 2);
    u = *e;
    free(e);
    return u;
}
```

```click
verifying "t.c";

extern int32* get() {
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}
extern void drop_at(int32** x) {
    owns *x;
    requires *x != 0;
    consumes (*x)[0..1];
    consumes allocation(*x, 4);
    ensures *x == old(*x);
}

int32 set_again() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}

int32 set_again_after_two_breaks() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}

int32 another_block() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
