verifying "t.c";
resource blk(q: int32*) { field v: int32; owns q[0..1]; owns allocation(q, 4); fact q != 0; }
resource holder(b: struct box*) { field c: int32*; field w: int32; owns b->cell; fact b->cell == c; owns in: blk(b->cell); fact in.v == w; }
extern int32* mk() { produces h: blk(result); }
extern void drop(int32* n) { consumes h: blk(n); }
extern void touch(struct box* b) { owns h: holder(b); }
extern void keep(struct box* b) { owns h: holder(b); ensures h.c == old(h.c); }
int32 f(struct box* b, int32 k) { owns h: holder(b); ensures 0 == 0; } by {
    step_until(loop(0).entry);
    loop { decreases k; owns h: holder(b); invariant h.c == old(h.c); maintain by { step(keep, { h: h }); step(); let { h: t0 } = step(mk, {}); step(); step(drop, { h: t0 }); step_until(loop.back_edge); } }
    step_until(function.exit);
    close();
}
