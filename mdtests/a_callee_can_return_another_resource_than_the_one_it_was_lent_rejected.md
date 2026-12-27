# A callee can return another resource than the one it was lent

`renew` opens the `bx(b)` it was lent and gives back the one `refill` made, whose
pointer can differ. A caller cannot take `b->p` to be what it was: `f` returns 0
when `refill` stores another pointer.

```c filename=renew.c
struct box { int *p; };
void refill(struct box *b, int *n);
void renew(struct box *b, int *n) { refill(b, n); }
int f(struct box *b, int *n) {
    int *before = b->p;
    renew(b, n);
    return b->p == before;
}
```

```click
verifying "renew.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
}

extern void refill(struct box* b, int32* n) {
    consumes b->p;
    produces bx(b);
}

void renew(struct box* b, int32* n) { owns bx(b); } by {
    unfold(bx(b));
    step();
    step_until(function.exit);
    close();
}

int32 f(struct box* b, int32* n) {
    owns bx(b);
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```
