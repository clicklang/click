# a block freed after a loop moved its inner owner is unusable

The inner boxes move from one outer resource to the other in the loop.

```c filename=owner.c
struct box { int *p; };
struct w { struct box *b; struct box *c; };
void endw(struct w *w);
int f(struct w *w, struct w *v, int k) {
    int *x = w->b->p;
    int i = 0;
    while (i < k) {
        struct box *t = w->b;
        w->b = v->b;
        v->b = t;
        i = i + 1;
    }
    endw(v);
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

extern void endw(struct w* w) {
    consumes wr(w);
    produces w->b;
}

int32 f(struct w* w, struct w* v, int32 k) {
    consumes wr(v);
    produces v->b;
    owns wr(w);
    ensures 0 == 0;
} by {
    unfold(wr(w));
    unfold(bx(w->b));
    step();
    step();
    fold(bx(w->b));
    fold(wr(w));
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        invariant 0 <= i;
        owns wr(w);
        owns wr(v);
        maintain by {
            unfold(wr(w));
            unfold(wr(v));
            step();
            step();
            step();
            step();
            step();
            fold(wr(w));
            fold(wr(v));
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
