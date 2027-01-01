# A call that keeps a cell keeps the witness tied to it

The body ties the witness to `b->p` after the call as before it, so the
contract's `b->p == old(b->p)` reaches the witness.

```c filename=kept.c
struct box { int *p; int k; };
void g(struct box *b);
int f(struct box *b) {
    g(b);
    return 0;
}
```

```click
verifying "kept.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
}

extern void g(struct box* b) {
    owns bx(b);
    ensures b->p == old(b->p);
}

int32 f(struct box* b) {
    owns bx(b);
    ensures result == 0;
} by {
    let { q: before } = unfold(bx(b));
    fold(bx(b));
    step();
    let { q: after } = unfold(bx(b));
    have before == after by close();
    fold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
