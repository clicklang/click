# a block given up by its place ends the pointers saved before

`drop(b->p)` gets the block by its place, not with a resource that hides it.
After `ref` that may be the block saved in `x`.

```c filename=owner.c
struct box { int *p; };
void ref(struct box *b);
void drop(int *p);
int f(struct box *b) {
    int *x = b->p;
    ref(b);
    drop(b->p);
    return x == 0;
}
```

```click
verifying "owner.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void ref(struct box* b) { owns bx(b); }

extern void drop(int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
}

int32 f(struct box* b) {
    consumes bx(b);
    produces b->p;
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    unfold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
