verifying "fold_self_return_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void lose(int32* a) { consumes allocation(a, 4); consumes a[0..1]; produces box(0); } by { fold(blk(a)); fold(box(0)); step_until(function.exit); close(); }
