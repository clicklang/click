# A block folded by its cell is usable after a call that keeps it

The block is folded as `cell(b->p)`, not by the name the box gave it. `keep` keeps
the pointer, so `x` is still of the block in the box.

```c filename=t.c
struct box { int *p; };
void keep(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    keep(b);
    return x == 0;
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

extern void keep(struct box* b) {
    owns bx(b);
    ensures b->p == old(b->p);
}

int32 f(struct box* b) {
    owns bx(b);
} by {
    unfold(bx(b));
    unfold(cell(b->p));
    step();
    step();
    fold(cell(b->p));
    fold(bx(b));
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
