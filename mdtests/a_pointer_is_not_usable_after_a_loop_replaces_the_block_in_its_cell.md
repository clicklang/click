# A pointer is not usable after a loop replaces the block in its cell

The holder owns the block its cell points to. Each pass frees that block and puts a
new one in the cell, so after the loop `p` may point to a freed block.

```c filename=t.c
struct box { int *cell; };
int *mk(void);
void drop(int *n);
int f(struct box *b, int k) {
    int *p = b->cell;
    while (k > 0) {
        drop(b->cell);
        b->cell = mk();
        k = k - 1;
    }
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

int32 f(struct box* b, int32 k) {
    owns h: holder(b);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        owns h: holder(b);
        maintain by {
            let { in: old_block } = unfold(h);
            step(drop, { h: old_block });
            let { h: new_block } = step(mk, {});
            step();
            let h = fold(holder(b), { c: b->cell, w: new_block.v, in: new_block });
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
