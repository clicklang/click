# A pointer in a later field named in one case is not usable after a call may free its block

The case is not known, and the cell that names the block is not the first of its
struct.

```c filename=t.c
struct node { int value; };
struct owner { int n; struct node *item; };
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

spec enum Maybe { None, Some(int32) }

resource opt(o: struct owner*) {
    field m: Maybe;
    field item: struct node*;
    match m {
        Maybe::None => {
            owns *o;
            fact item == 0;
        },
        Maybe::Some(v) => {
            owns *o;
            fact o->item == item;
            owns *(o->item);
            owns allocation(o->item, 4);
        }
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
