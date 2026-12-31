# A pointer named by a resource inside a known case is not usable after a call may free its block

The case is known, but what `blk` states inside it is not among the caller's facts
before it is unfolded. `may` may free the block that it names.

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
    requires first.m == Maybe::Some(5);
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
