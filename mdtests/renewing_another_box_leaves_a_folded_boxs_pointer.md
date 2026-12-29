# Renewing another box leaves a folded box's pointer

The call is given `bx(c)` only. `renewing_a_folded_box_may_change_its_pointer.md`
renews `b`.

```c filename=t.c
struct box { int *p; };
void renew(struct box *c);
int f(struct box *b, struct box *c) {
    int *q;
    int d;
    q = b->p;
    renew(c);
    d = q == b->p;
    return d;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

extern void renew(struct box* c) {
    owns bx(c);
}

int32 f(struct box* b, struct box* c) {
    owns bx(b);
    owns bx(c);
    ensures 0 == 0;
} by {
    step();
    step();
    unfold(bx(b));
    step();
    fold(bx(b));
    step();
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
    close();
}
```

```expect
pass
```
