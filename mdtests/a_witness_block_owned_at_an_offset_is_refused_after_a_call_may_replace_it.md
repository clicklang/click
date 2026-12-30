# A witness block owned at an offset is refused after a call may replace it

The program is correct, but Click takes `q` to be the same pointer after the call, and the
call may have freed that block, so `q - 1` is refused. The clause can name the block by the
cell instead: `owns allocation(b->p, 8);`, as in
`a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md`.

```c filename=t.c
struct box { int *p; };
void op(struct box *b);
int f(struct box *b) {
    int *x = b->p;
    int u = x == 0;
    op(b);
    return u;
}
```

```click
verifying "t.c";

resource st(b: struct box*) {
    let q: int32* where b->p == q - 1;
    owns b->p;
    owns b->p[0..2];
    owns allocation(q - 1, 8);
}

extern void op(struct box* b) {
    owns st(b);
}

int32 f(struct box* b) {
    owns st(b);
    ensures 0 == 0;
} by {
    let { q: q0 } = unfold(st(b));
    step();
    step();
    step();
    step();
    fold(st(b));
    step(op);
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
