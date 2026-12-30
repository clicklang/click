# A stored copy of a pointer from the pass before is not read after a free

`z` is stored in an array before `set` frees its block, and read from there
after it.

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
        struct node *s[1];
        s[0] = z;
        struct node *n = malloc(4);
        if (n == 0) return u;
        n->value = i;
        set(a, n);
        u = s[0] == 0;
        z = n;
        i = i + 1;
    }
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
            step();
            step();
            if n == 0 {
                step_until(function.exit);
                close();
            } else {
                step_until(call(set, 0).entry);
                let { after: held } = step(set, { before: held });
                step_until(loop(0).back_edge);
                close();
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the next pass of the loop may read the local `z` after a free, and this pass leaves `z` pointing into a block that a resource holds; state in an invariant which block that is, such as `z == h.p`, or assign `z` at the start of each pass
```
