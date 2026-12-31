# A pointer named by a resource inside one case is not usable after a call may free its block

The case is not known. If `opt` owns a block, `blk` inside it does, and says that
the block is the one at `item`, which is `z`. `may` may free it.

```c filename=t.c
struct node { int value; };
struct owner { struct node *item; struct node *other; };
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

resource blk(p: struct node*, q: struct node*) {
    owns *p;
    owns allocation(p, 4);
    fact p == q;
}

resource opt(o: struct owner*) {
    field m: Maybe;
    field item: struct node*;
    match m {
        Maybe::None => {
            owns *o;
            fact o->item == item;
            fact o->item == 0;
        },
        Maybe::Some(v) => {
            owns *o;
            owns blk(o->item, item);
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
