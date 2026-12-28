verifying "t.c";
resource blk(q: int32*) { field v: int32; owns q[0..1]; owns allocation(q, 4); fact q != 0; }
resource holder(b: struct box*) { field c: int32*; field w: int32; owns b->cell; fact b->cell == c; owns in: blk(b->cell); fact in.v == w; }
extern int32* mk() { produces h: blk(result); }
extern void drop(int32* n) { consumes h: blk(n); }
void touch(struct box* b) { owns h: holder(b); } by {
    step();
    let { h: t0 } = step(mk, {});
    step();
    let { in: i0 } = unfold(h);
    step(drop, { h: i0 });
    step();
    let h = fold(holder(b), { c: b->cell, w: t0.v, in: t0 });
    step_until(function.exit);
    close();
}
int32 f(struct box* b) { owns h: holder(b); ensures 0 == 0; } by { step(); step(); step(); step(); step(touch, { h: h }); step_until(function.exit); close(); }
