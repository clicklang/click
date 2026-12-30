# A pointer stays usable after a call that keeps the block in its cell

`keep` is lent the holder and says that its pointer is the one it had, so the holder
still owns the block `p` points to.

```c filename=t.c
struct box { int *cell; };
void keep(struct box *b);
int f(struct box *b) {
    int *p = b->cell;
    keep(b);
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

extern void keep(struct box* b) {
    owns h: holder(b);
    ensures h.c == old(h.c);
}

int32 f(struct box* b) {
    owns h: holder(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step(keep, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
