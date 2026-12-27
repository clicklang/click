# A loop that owns an abstract resource keeps a hidden pointer

The loop owns only `token(0)`, which has no body, so `bx(b)` is still the one `f`
folded before it.

```c filename=t.c
struct box { int *p; };
void tick(void);
int f(struct box *b) {
    int *q = b->p;
    for (int i = 0; i < 2; i++) { tick(); }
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
    step_until(loop(0).entry);
    fold(bx(b));
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
        owns token(0);
    }
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
pass
```
