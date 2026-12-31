# a pointer into a resource lent in one arm is unusable after the branch

`wr` hides no pointer itself, but the `bx` inside it does, and `lk` may replace
its block.

```c filename=owner.c
struct box { int *p; };
struct w { struct box *b; struct box *c; };
void lk(struct w *w);
int f(struct w *w, struct w *v, int k) {
    int *x = w->b->p;
    if (k) { lk(w); }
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

resource wr(w: struct w*) {
    owns w->b;
    owns bx(w->b);
}

extern void lk(struct w* w) { owns wr(w); }

int32 f(struct w* w, struct w* v, int32 k) {
    owns wr(w);
    ensures 0 == 0;
} by {
    unfold(wr(w));
    unfold(bx(w->b));
    step();
    step();
    fold(bx(w->b));
    fold(wr(w));
    branch {
        true => { step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
