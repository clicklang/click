# A call that takes an abstract resource keeps a hidden pointer

`tick` takes and returns `token(0)`, which has no body, so `bx(b)` is still the
one `f` folded before the call.

```c filename=t.c
struct box { int *p; };
void tick(void);
int f(struct box *b) {
    int *q = b->p;
    tick();
    return q == b->p;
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

int32 f(struct box* b) {
    owns bx(b);
    owns token(0);
    ensures result == 1;
} by {
    unfold(bx(b));
    step_until(statement(1).entry);
    fold(bx(b));
    step();
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
pass
```
