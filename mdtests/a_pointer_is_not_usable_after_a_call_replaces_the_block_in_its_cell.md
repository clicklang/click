# A pointer is not usable after a call replaces the block in its cell

`renew` is lent the holder and gives it back at the same `b`, but the holder owns
another block then. Its contract does not say that the cell is unchanged, so `p` may
point to a freed block after the call.

```c filename=t.c
struct box { int *cell; };
int *mk(void);
void drop(int *n);
void renew(struct box *b) {
    int *n = mk();
    drop(b->cell);
    b->cell = n;
}
int f(struct box *b) {
    int *p = b->cell;
    renew(b);
    return p == 0;
}
```

```click
verifying "t.c";

resource blk(q: int32*) {
    field v: int32;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

resource holder(b: struct box*) {
    field c: int32*;
    field w: int32;
    owns b->cell;
    fact b->cell == c;
    owns in: blk(b->cell);
    fact in.v == w;
}

extern int32* mk() { produces h: blk(result); }
extern void drop(int32* n) { consumes h: blk(n); }

void renew(struct box* b) {
    owns h: holder(b);
} by {
    step();
    let { h: new_block } = step(mk, {});
    step();
    let { in: old_block } = unfold(h);
    step(drop, { h: old_block });
    step();
    let h = fold(holder(b), { c: b->cell, w: new_block.v, in: new_block });
    step_until(function.exit);
    close();
}

int32 f(struct box* b) {
    owns h: holder(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step(renew, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
