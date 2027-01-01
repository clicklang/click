# A read through a pointer to a replaced witness block is refused

`renew` may free the block that `x` points to and store another one. The resource names
its block only by the witness `q`, so the block that `e` holds after the call is not
known to be the one at `x`.

```c filename=t.c
struct box { int *p; };
void renew(struct box *b);
int f(struct box *e) {
    int *x = e->p;
    renew(e);
    return *x;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

extern void renew(struct box* b) {
    owns bx(b);
}

int32 f(struct box* e) {
    owns bx(e);
    ensures 0 == 0;
} by {
    step();
    unfold(bx(e));
    step();
    fold(bx(e));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `views e->p[0..1]`
```
