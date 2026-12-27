# A saved new block stays new after an unrelated call

`s` is what `renew` left in `bx(b)`, perhaps a new block. A call about another box
does not make `q`, kept from before, good to compare with it.

```c filename=t.c
struct box { int *p; };
void renew(struct box *b);
void touch(struct box *c);
int f(struct box *b, struct box *c) {
    int *q = b->p;
    renew(b);
    int *s = b->p;
    touch(c);
    int d = q == s;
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

extern void renew(struct box* b) { owns bx(b); }

extern void touch(struct box* c) { owns bx(c); }

int32 f(struct box* b, struct box* c) {
    owns bx(b);
    owns bx(c);
    ensures result == 0 or result == 1;
} by {
    unfold(bx(b));
    step_until(statement(1).entry);
    fold(bx(b));
    step();
    unfold(bx(b));
    step_until(statement(3).entry);
    fold(bx(b));
    step();
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
