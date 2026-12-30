# two owners of plain memory fold again after their blocks are swapped

The same with the block owned directly by the body.

```c filename=owner.c
struct box { int *p; };
int f(struct box *b, struct box *e) {
    int *t = b->p;
    b->p = e->p;
    e->p = t;
    return 0;
}
```

```click
verifying "owner.c";

resource hd(x: int32*) {
    let r: int32* where r == x;
    owns r[0..1];
    owns allocation(r, 4);
}

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

int32 f(struct box* b, struct box* e) {
    owns bx(b);
    owns bx(e);
    ensures 0 == 0;
} by {
    unfold(bx(b));
    unfold(bx(e));
    step_until(function.exit);
    fold(bx(b));
    fold(bx(e));
    close();
}
```

```expect
pass
```
