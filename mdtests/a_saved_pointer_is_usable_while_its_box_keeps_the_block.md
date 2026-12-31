# A saved pointer is usable while its box keeps the block

The contract of `look` says that the box keeps its block. In the loop an invariant
says so, and beside the branch the proof splits first.

```c filename=t.c
struct box { int *p; };
void look(struct box *b);
int straight(struct box *b) {
    int *x = b->p;
    look(b);
    return x[0];
}
int looped(struct box *b) {
    int *x = b->p;
    int i = 0;
    while (i < 1) {
        look(b);
        i = i + 1;
    }
    return x[0];
}
int branched(struct box *b, int k) {
    int *x = b->p;
    if (k) {
        look(b);
    }
    return x[0];
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

extern void look(struct box* b) { owns held_box(b); ensures b->p == old(b->p); }

int32 straight(struct box* b) {
    owns held_box(b);
    ensures 0 == 0;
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

int32 looped(struct box* b) {
    owns held_box(b);
    ensures 0 == 0;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    step_until(loop(0).entry);
    loop {
        decreases 1 - i;
        invariant 0 <= i and i <= 1;
        owns held_box(b);
        invariant b->p == x;
    }
    unfold(held_box(b));
    step_until(function.exit);
    fold(held_box(b));
    close();
}

int32 branched(struct box* b, int32 k) {
    owns held_box(b);
    ensures 0 == 0;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    if k != 0 {
        step();
        step();
        unfold(held_box(b));
        step_until(function.exit);
        fold(held_box(b));
        close();
    } else {
        step();
        unfold(held_box(b));
        step_until(function.exit);
        fold(held_box(b));
        close();
    }
}
```

```expect
pass
```
