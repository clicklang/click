# A cell tied to a witness may change in a call

`g` gives `bx(b)` back around another pointer, so `b->p` is not known to be what
it was, and `f` can return 0.

```c filename=moved.c
struct box { int *p; int k; };
int other;
void g(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    g(b);
    int u = x == b->p;
    return u;
}
```

```click
verifying "moved.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
}

extern void g(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b) {
    owns bx(b);
    ensures result == 1;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
