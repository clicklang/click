# A hidden pointer stays the same beside another resource

The call, the branch and the `with` block take only the other box, so the box at
`b` still hides the pointer it hid.

```c filename=t.c
struct box { int *p; };
void renew(struct box *b);
int called(struct box *b, struct box *c) {
    int *x = b->p;
    renew(c);
    return x == b->p;
}
int branched(struct box *b, struct box *c, int k) {
    int *x = b->p;
    if (k) {
        renew(c);
    }
    return x == b->p;
}
int within(struct box *b, struct box *c, int *w) {
    int *x = b->p;
    w[0] = 1;
    return x == b->p;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void renew(struct box* b) { owns held_box(b); }

int32 called(struct box* b, struct box* c) {
    owns held_box(b);
    owns held_box(c);
    ensures result == 1;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    step();
    unfold(held_box(b));
    step_until(function.exit);
    fold(held_box(b));
    close();
}

int32 branched(struct box* b, struct box* c, int32 k) {
    owns held_box(b);
    owns held_box(c);
    ensures result == 1;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    branch { true => { step(); } false => { } }
    unfold(held_box(b));
    step_until(function.exit);
    fold(held_box(b));
    close();
}

int32 within(struct box* b, struct box* c, int32* w) {
    owns held_box(b);
    owns held_box(c);
    owns w[0..1];
    ensures result == 1;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    with(held_box(c)) { step(); }
    unfold(held_box(b));
    step_until(function.exit);
    fold(held_box(b));
    close();
}
```

```expect
pass
```
