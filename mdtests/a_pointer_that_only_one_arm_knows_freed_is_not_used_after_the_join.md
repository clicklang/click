# A pointer that only one arm knows freed is not used after the join

`refill` frees the block that `b->p` names after `look`. Only `look`'s promise says that
`x` points to that block, and the join does not keep it.

```c filename=t.c
struct box { int *p; };

/* Frees b->p and stores a new block there. */
void refill(struct box *b);
void look(struct box *b);

int f(struct box *b, int first, int second) {
    int u = 0;
    int *x = b->p;
    if (first) {
        look(b);
        refill(b);
    }
    u = x == 0;
    return u;
}
```

```click
verifying "t.c";

resource full(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

extern void refill(struct box* b) {
    owns full(b);
}

extern void look(struct box* b) {
    owns full(b);
    ensures b->p == old(b->p);
}

int32 f(struct box* b, int32 first, int32 second) {
    owns full(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
