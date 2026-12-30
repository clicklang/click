# A pointer from a box that was never lent is usable

Only `a` is lent and given away. `t` is of the block in `b`.

```c filename=t.c
struct box { int *p; };
void look(struct box *b);
void end(struct box *b);
int f(struct box *a, struct box *b) {
    int *s = a->p;
    look(a);
    int *t = b->p;
    end(a);
    return t == 0;
}
```

```click
verifying "t.c";

resource cell(x: int32*) {
    owns x[0..1];
    owns allocation(x, 4);
}

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns cell(q);
}

extern void look(struct box* b) {
    owns bx(b);
}

extern void end(struct box* b) {
    consumes bx(b);
}

int32 f(struct box* a, struct box* b) {
    consumes bx(a);
    owns bx(b);
} by {
    unfold(bx(a));
    step();
    step();
    fold(bx(a));
    step();
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
