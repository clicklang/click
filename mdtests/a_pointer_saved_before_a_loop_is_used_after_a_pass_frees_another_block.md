# A pointer saved before a loop is used after a pass frees another block

The invariant says that `a` still holds the block of `z`, so freeing the block of
`b` does not matter.

```c filename=t.c
#include <stdlib.h>
struct node { int value; };
struct owner { struct node *item; };
void finish(struct owner *o);

int f(struct owner *a, struct owner *b, int k) {
    int u = 0;
    int i = 0;
    struct node *z = a->item;
    while (i < k) {
        if (i == 2) {
            finish(b);
            u = z == 0;
            finish(a);
            return u;
        }
        i = i + 1;
    }
    finish(a);
    finish(b);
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
    fact o->item == item;
    fact o->item != 0;
}

extern void finish(struct owner* o) {
    consumes held: owned(o);
    produces *o;
}

int32 f(struct owner* a, struct owner* b, int32 k) {
    consumes first: owned(a);
    consumes second: owned(b);
    ensures true;
} by {
    let {} = unfold(first);
    step();
    step();
    step();
    let first = fold(owned(a), { item: a->item });
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns first: owned(a);
        owns second: owned(b);
        invariant a->item == z;
        maintain by {
            if i == 2 {
                step_until(call(finish, 0).entry);
                step(finish, { held: second });
                step();
                step(finish, { held: first });
                step_until(function.exit);
                close();
            } else {
                step_until(loop(0).back_edge);
                close();
            }
        }
    }
    step(finish, { held: first });
    step(finish, { held: second });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
