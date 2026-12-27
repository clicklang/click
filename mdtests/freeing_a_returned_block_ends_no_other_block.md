# Freeing a returned block ends no other block

Only the block `rep` was given ends with the one it returned.

```c filename=t.c
#include <stdlib.h>
int *rep(int *x);
void drop(int *x);
int another_block(int *d, int *k) {
    int *w = k;
    int u = 0;
    d = rep(d);
    free(d);
    u = w == 0;
    free(k);
    return u;
}
int the_new_block(int *d) {
    int u = 0;
    int *w = 0;
    d = rep(d);
    w = d;
    u = w == 0;
    free(d);
    return u;
}
int after_the_other_is_freed(int *d, int *k) {
    int *w = 0;
    int u = 0;
    d = rep(d);
    w = d;
    free(k);
    u = w == 0;
    free(d);
    return u;
}
```

```click
verifying "t.c";

extern int32* rep(int32* x) {
    requires x != 0;
    consumes x[0..1];
    consumes allocation(x, 4);
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}
extern void drop(int32* x) {
    requires x != 0;
    consumes x[0..1];
    consumes allocation(x, 4);
}

int32 another_block(int32* d, int32* k) {
    requires d != 0;
    requires k != 0;
    consumes k[0..1];
    consumes allocation(k, 4);
    consumes d[0..1];
    consumes allocation(d, 4);
    ensures true;
} by {
    step_until(function.exit);
    close();
}

int32 the_new_block(int32* d) {
    requires d != 0;
    consumes d[0..1];
    consumes allocation(d, 4);
    ensures true;
} by {
    step_until(function.exit);
    close();
}

int32 after_the_other_is_freed(int32* d, int32* k) {
    requires d != 0;
    requires k != 0;
    consumes k[0..1];
    consumes allocation(k, 4);
    consumes d[0..1];
    consumes allocation(d, 4);
    ensures true;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
