# A hidden block held since entry is compared after a call that returns no block

The call cannot have put a new block in `bx(b)`, although it gives the hidden pointer another name.

```c filename=t.c
struct box { int *p; };
void tick(void);
int f(struct box *b, int *q) {
    tick();
    int d = q == b->p;
    return d;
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

abstract resource token(n: int32);
extern void tick() { owns token(0); }

int32 f(struct box* b, int32* q) {
    owns bx(b);
    owns token(0);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(1).entry);
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
pass
```
