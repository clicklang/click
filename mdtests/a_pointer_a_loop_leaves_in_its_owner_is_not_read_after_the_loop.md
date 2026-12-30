# A pointer a loop leaves in its owner is not read after the loop

The first pass leaves its block in `z` and in the owner. A later pass frees it.

```c filename=t.c
#include <stdlib.h>
struct node { int value; };
struct owner { struct node *item; };

void set(struct owner *o, struct node *n) {
    free(o->item);
    o->item = n;
}

int f(struct owner *a, int k) {
    int u = 0;
    struct node *z = 0;
    int i = 0;
    while (i < k) {
        struct node *n = malloc(4);
        if (n == 0) return u;
        n->value = i;
        set(a, n);
        if (i == 0) {
            z = n;
        }
        i = i + 1;
    }
    u = z == 0;
    return u;
}
```

```click
verifying "t.c";

resource owned(o: struct owner*) {
    field item: struct node*;
    owns *o;
    owns *(o->item);
    owns allocation(o->item, 4);
    fact aligned(o->item, 4);
    fact o->item == item;
    fact o->item != 0;
}

void set(struct owner* o, struct node* n) {
    consumes before: owned(o);
    consumes *n;
    consumes allocation(n, 4);
    requires n != 0;
    produces after: owned(o);
    ensures after.item == n;
} by {
    let {} = unfold(before);
    step_until(function.exit);
    let after = fold(owned(o), { item: o->item });
    close();
}

int32 f(struct owner* a, int32 k) {
    owns held: owned(a);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns held: owned(a);
        maintain by {
            step();
            step();
            if n == 0 {
                step_until(function.exit);
                close();
            } else {
                step_until(call(set, 0).entry);
                let { after: held } = step(set, { before: held });
                if i == 0 {
                    step_until(loop(0).back_edge);
                } else {
                    step_until(loop(0).back_edge);
                }
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
