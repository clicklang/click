verifying "put_2_fold_two.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }
void put(int32* p) { consumes allocation(p, 4); consumes p[0..1]; produces box(0); } by { fold(blk(p)); fold(box(0)); step_until(function.exit); close(); }
void run(int32* a, int32* b) { consumes allocation(a, 4); consumes a[0..1]; consumes allocation(b, 4); consumes b[0..1]; produces two(0); } by { step(); step(); fold(two(0)); step_until(function.exit); close(); }
