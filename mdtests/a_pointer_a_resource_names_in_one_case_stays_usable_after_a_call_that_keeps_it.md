# A pointer a resource names in one case stays usable after a call that keeps it

`may` promises that `item` is unchanged. It is not null, so the resource is in the
case that owns the block at `item`.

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

spec enum Maybe { None, Some(int32) }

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
            fact o->item == item;
            owns *(o->item);
            owns allocation(o->item, 4);
        }
    }
}

extern void may(struct owner* o) {
    owns held: opt(o);
    ensures held.item == old(held.item);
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
pass
```
