# a block freed after each arm lent its owner is unusable

Both arms lend the box, and the contract says that the block stays. The block
freed after the branch is still the one the saved pointer is into.

```c filename=arms.c
struct box { int *p; };
void look(struct box *b);
void end(struct box *b);
int f(struct box *b, int k) {
    int *x = b->p;
    if (k) {
        look(b);
    } else {
        look(b);
    }
    end(b);
    return x == 0;
}
```

```click
verifying "arms.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

extern void look(struct box* b) {
    owns bx(b);
    ensures b->p == old(b->p);
}

extern void end(struct box* b) {
    consumes bx(b);
    produces b->p;
}

int32 f(struct box* b, int32 k) {
    consumes bx(b);
    produces b->p;
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    branch {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
