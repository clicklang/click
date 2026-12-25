verifying "unfold_both_refold_one.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void lose() { consumes 2 of box(0); produces box(0); } by { let { q: x } = unfold(box(0)); let { q: y } = unfold(box(0)); fold(box(0)); step_until(function.exit); close(); }
