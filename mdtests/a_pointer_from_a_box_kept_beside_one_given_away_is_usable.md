# A pointer from a box kept beside one given away is usable

Both boxes are opened and folded again before `end` takes `b`. The block at `y` is
in `c`, which the function still holds.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
int f(struct box *b, struct box *c) {
    int *y = c->p;
    end(b);
    return y == 0;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void end(struct box* b) {
    consumes bx(b);
}

int32 f(struct box* b, struct box* c) {
    consumes bx(b);
    owns bx(c);
} by {
    unfold(bx(b));
    unfold(bx(c));
    step();
    step();
    fold(bx(b));
    fold(bx(c));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
