# A pointer a resource names under an `if` is not usable after a call may free its block

Whether the resource owns a block is not known. If it does, that is the one at
`item`, which is `z`, and `may` may free it.

```c filename=t.c
struct node { int value; };
struct owner { struct node *item; };
void may(struct owner *o);
int f(struct owner *a, struct node *z) {
    int u = 0;
    may(a);
    u = z == 0;
    return u;
}
```

```click
verifying "t.c";

resource opt(o: struct owner*) {
    field item: struct node*;
    if o != 0 {
        owns *o;
        fact o->item == item;
        owns *(o->item);
        owns allocation(o->item, 4);
    }
}

extern void may(struct owner* o) {
    owns held: opt(o);
}

int32 f(struct owner* a, struct node* z) {
    owns first: opt(a);
    requires first.item == z;
    requires z != 0;
    ensures 0 == 0;
} by {
    step();
    step();
    step(may, { held: first });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
