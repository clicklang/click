# A block in a folded resource is compared after an unfold

`box_block(b)` owns the block that `b->p` points to. Opened, it shows that `b->p` is
live, and the view shows that `q` is.
`a_block_still_folded_is_not_compared_with_a_stale_pointer.md` is the refusal.

```c filename=t.c
struct box { int *p; };
void other(int *x);
int f(struct box *b, int *q) {
    int x = 0;
    other(&x);
    return q == b->p;
}
```

```click
verifying "t.c";

resource box_block(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void other(int32* x) {
    owns *x;
}

int32 f(struct box* b, int32* q) {
    owns box_block(b);
    views q[0..1];
    ensures result == 0 or result == 1;
} by {
    step_until(statement(2).entry);
    let { q: held } = unfold(box_block(b));
    step_until(function.exit);
    fold(box_block(b));
    close();
}
```

```expect
pass
```
