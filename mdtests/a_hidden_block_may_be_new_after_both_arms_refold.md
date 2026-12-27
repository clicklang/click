# A hidden block may be new after both arms refold its resource

`renew` can put a new block in `bx(b)`. Folding it again in each arm does not make
`q`, kept from before, good to compare.

```c filename=t.c
struct box { int *p; };
void renew(struct box *b);
int f(struct box *b, int n) {
    int *q = b->p;
    int d;
    renew(b);
    if (n) { d = 0; } else { d = 1; }
    d = q == b->p;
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

int32 f(struct box* b, int32 n) {
    owns bx(b);
    ensures result == 0 or result == 1;
} by {
    unfold(bx(b));
    step_until(statement(2).entry);
    fold(bx(b));
    step();
    branch {
        true => { unfold(bx(b)); fold(bx(b)); step(); }
        false => { unfold(bx(b)); fold(bx(b)); step(); }
    }
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
