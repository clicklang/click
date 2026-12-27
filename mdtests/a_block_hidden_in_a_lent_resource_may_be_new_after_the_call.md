# A block hidden in a lent resource may be new after the call

The callee can free the block `bx(b)` hides and put a new one there, and `q` may have been kept from the old one.

```c filename=t.c
struct box { int *p; };
void lend(struct box *b);
int f(struct box *b, int *q) {
    lend(b);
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

extern void lend(struct box* b) { owns bx(b); }

int32 f(struct box* b, int32* q) {
    owns bx(b);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(1).entry);
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
