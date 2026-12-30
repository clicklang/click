# A pointer a loop leaves null is used after a later free

A pass assigns `z`, and `finish(b)` frees a block after the loop. The invariant and
the false guard say that `z` is null by then, so it is in no block.

```c filename=t.c
struct owner { int *item; };
void finish(struct owner *o);

int f(struct owner *b, int *z, int k) {
    int i = 0;
    while (i < k) {
        z = 0;
        i = i + 1;
    }
    finish(b);
    return z == 0;
}
```

```click
verifying "t.c";

resource owned(o: struct owner*) {
    field cell: int32*;
    owns *o;
    owns *(o->item);
    owns allocation(o->item, 4);
    fact o->item == cell;
}

extern void finish(struct owner* o) {
    consumes held: owned(o);
}

int32 f(struct owner* b, int32* z, int32 k) {
    consumes held: owned(b);
    requires 0 < k;
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns held: owned(b);
        invariant i <= k;
        invariant i == 0 or z == 0;
    }
    step(finish, { held: held });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
