# A returned list head is not compared with a pointer that may be stale

`list(n)` owns a block unless `n` is null, which nothing decides here.

```c filename=t.c
#include <stdlib.h>
struct node { int v; struct node *next; };
struct node *mkl(void);
void fl(struct node *n);
int f(int *p, struct node *q) {
    free(p);
    struct node *n = mkl();
    int d = q == n;
    fl(n);
    return d;
}
```

```click
verifying "t.c";

resource list(n: struct node*) {
    if n != 0 {
        owns allocation(n, sizeof(struct node));
        owns *n;
        owns list(n->next);
    }
}

extern struct node* mkl() {
    produces list(result);

}

extern void fl(struct node* n) {
    consumes list(n);
}

int32 f(int32* p, struct node* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    step();
    step();
    step_until(function.exit);
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
