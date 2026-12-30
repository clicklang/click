# A pointer tied to the field of another owner is used after a call frees a block

`finish(a)` frees the block that `a` holds. The contract ties `z` to a field of the
resource of `b`, so `z` stays usable.

```c filename=t.c
struct node { int value; };
struct owner { struct node *item; };
void finish(struct owner *o);

int f(struct owner *a, struct owner *b, struct node *z) {
    finish(a);
    return z == 0;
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

int32 f(struct owner* a, struct owner* b, struct node* z) {
    consumes first: owned(a);
    owns second: owned(b);
    requires second.item == z;
    ensures true;
} by {
    step(finish, { held: first });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
