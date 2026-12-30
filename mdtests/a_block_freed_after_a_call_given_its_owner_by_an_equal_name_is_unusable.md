# a block freed after a call given its owner by an equal name is unusable

`rn(c)` gets the box as `c`, which equals `b`, and may put another block in it.
The pointer saved before is then of a block that may be gone once `end` returns.

```c filename=owner.c
struct box { int *p; };
void rn(struct box *b);
void end(struct box *b);
int f(struct box *b, struct box *c, int k) {
    int *x = b->p;
    rn(c);
    end(b);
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
    fact q != 0;
}

extern void rn(struct box* b) { owns bx(b); }

extern void end(struct box* b) {
    consumes bx(b);
    produces b->p;
}

int32 f(struct box* b, struct box* c, int32 k) {
    requires b == c;
    consumes bx(b);
    produces b->p;
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
